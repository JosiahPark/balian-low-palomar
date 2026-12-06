module

public import BLTAudit.Basic
public import BLTAudit.OscillatorOperator
public import BLTAudit.OscillatorGaussian
public import BLTAudit.OscillatorQuasimode
public import BLTAudit.PolyGaussChain
public import BLTAudit.PolyGaussBound
public import BLTAudit.PointwiseResidual
public import BLTAudit.PeriodizationTail
public import BLTAudit.PeriodizedOperator
public import BLTAudit.SampledGaussSum

@[expose] public section

/-!
# L3e6. The residual bound, the statement of L3

With `h = 1/d`, `x_j = j.val / d` (`j : ZMod (d * d)`), the corrected Gaussian `u = quasiU h = oscPhi + h² quasiPsi`
(L3e3c), its periodization `v_d j = (periodize d u j : ℂ)` (`quasiV`, L3d), `Λ_d = 2π − π² h²/2` and the sampled norm
`sampledNorm d b = √(h ∑_j ‖b j‖²)`, this file proves (`oscillator_residual`)

  there is `C ≥ 0` with `sampledNorm d (oscQ d v_d − Λ_d • v_d) ≤ C h⁴` for every `d ≥ 1`

(the item asks for `d ≥ D` for some `D`; here `D = 1`), with `C = √sampledConst · C₀`, `C₀` the constant of
`pointwise_residual` (L3e3).

Route: `perOp_quasiU` writes `perOp d u y = R h y + Λ_d u y` exactly (`R = residualR` of L3e3c, `perOp` of L3e4), so by
`oscQ_periodize` (L3e4) the `j`-th entry of `oscQ d v_d − Λ_d v_d` is `∑' k, R h (x_j + k d)` (`residual_entry`); its
modulus is at most `∑' k, |R h (x_j + k d)|`, and `sampled_gauss_sum` (L3e5) with `|R h y| ≤ C₀ h⁴ e^{−y²}` (L3e3) bounds
`h ∑_j (∑' k, |R h (x_j + k d)|)²` by `sampledConst (C₀ h⁴)²`. The summability of `u` and `R h` along `x + dℤ` for every
real `x` (`summable_shift_of_gauss`) comes from `abs_shift_tsum_le` (L3e5) after moving `x` into `[0, d)`.

What this file does NOT prove: the spectral gap (L4), the eigenvector approximation (L5), [HA] (L6), and nothing toward
[HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- The sampled norm `√(h ∑_j ‖b j‖²)`, `h = 1/d`. -/
def sampledNorm (d : ℕ) [NeZero (d * d)] (b : ZMod (d * d) → ℂ) : ℝ :=
  Real.sqrt (1 / (d : ℝ) * ∑ j : ZMod (d * d), ‖b j‖ ^ 2)

/-- The periodized corrected Gaussian `v_d j = periodize d (quasiU (1/d)) j`. -/
def quasiV (d : ℕ) (j : ZMod (d * d)) : ℂ := ((periodize d (quasiU (1 / (d : ℝ))) j : ℝ) : ℂ)

/-- The residual vector `oscQ d v_d − Λ_d v_d`. -/
def residualVec (d : ℕ) [NeZero (d * d)] : ZMod (d * d) → ℂ :=
  oscQ d (quasiV d) - (((2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2 : ℝ)) : ℂ) • quasiV d

/-- A Gaussian-dominated function is summable along every coset `x + Dℤ`, `D ≥ 1`. -/
theorem summable_shift_of_gauss {D : ℝ} (hD : 1 ≤ D) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ y, |g y| ≤ B * Real.exp (-y ^ 2)) (x : ℝ) :
    Summable (fun k : ℤ => g (x + k * D)) := by
  have hD0 : 0 < D := by linarith
  have h1 : ((⌊x / D⌋ : ℤ) : ℝ) ≤ x / D := Int.floor_le _
  have h2 : x / D < ((⌊x / D⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : ((⌊x / D⌋ : ℤ) : ℝ) * D ≤ x := (le_div_iff₀ hD0).mp h1
  have h2' : x < (((⌊x / D⌋ : ℤ) : ℝ) + 1) * D := by
    first | exact (div_lt_iff₀ hD0).mp h2 | exact (div_lt_iff hD0).mp h2
  have e : (((⌊x / D⌋ : ℤ) : ℝ) + 1) * D = ((⌊x / D⌋ : ℤ) : ℝ) * D + D := by ring
  rw [e] at h2'
  have hx0 : 0 ≤ x - ((⌊x / D⌋ : ℤ) : ℝ) * D := by linarith
  have hxd : x - ((⌊x / D⌋ : ℤ) : ℝ) * D ≤ D := by linarith
  obtain ⟨hs, -⟩ := abs_shift_tsum_le hD hx0 hxd hB hg
  have hs' : Summable (fun k : ℤ => g (x - ((⌊x / D⌋ : ℤ) : ℝ) * D + k * D)) := by
    first
      | exact summable_abs_iff.mp hs
      | exact hs.of_abs
      | exact Summable.of_norm hs
  have hfun : (fun k : ℤ => g (x + k * D)) =
      (fun k : ℤ => g (x - ((⌊x / D⌋ : ℤ) : ℝ) * D + k * D)) ∘ (Equiv.addRight ⌊x / D⌋) := by
    funext k
    simp only [Function.comp_apply, Equiv.coe_addRight]
    congr 1
    push_cast
    ring
  rw [hfun]
  exact (Equiv.summable_iff (Equiv.addRight ⌊x / D⌋)).mpr hs'

/-- `|u y| ≤ A e^{−y²}` for `u = quasiU h`, `0 ≤ h ≤ 1`. -/
theorem quasiU_gauss_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h y : ℝ, 0 ≤ h → h ≤ 1 → |quasiU h y| ≤ A * Real.exp (-y ^ 2) := by
  obtain ⟨C₁, h₁0, h₁⟩ := polyPhi_abs_le 1
  obtain ⟨C₂, h₂0, h₂⟩ := polyPhi_abs_le qPoly
  rw [polyPhi_one] at h₁
  rw [polyPhi_qPoly] at h₂
  refine ⟨C₁ + C₂, by linarith, fun h y hh0 hh1 => ?_⟩
  have e1 := h₁ y
  have e2 := h₂ y
  have hh : h ^ 2 ≤ 1 := by nlinarith
  have hpos := Real.exp_pos (-y ^ 2)
  have htri : |quasiU h y| ≤ |oscPhi y| + h ^ 2 * |quasiPsi y| := by
    unfold quasiU
    calc |oscPhi y + h ^ 2 * quasiPsi y| ≤ |oscPhi y| + |h ^ 2 * quasiPsi y| := abs_add_le _ _
      _ = |oscPhi y| + h ^ 2 * |quasiPsi y| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
  nlinarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg h),
    mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg h₂0 hpos.le)]

/-- `perOp d u y = R h y + Λ_d u y` for `h = 1/d`, `u = quasiU h`. -/
theorem perOp_quasiU (d : ℕ) (y : ℝ) :
    perOp d (quasiU (1 / (d : ℝ))) y =
      residualR (1 / (d : ℝ)) y + (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) * quasiU (1 / (d : ℝ)) y := by
  have e : ∀ X : ℝ, X / (1 / (d : ℝ)) ^ 2 = X * (d : ℝ) ^ 2 := fun X => by
    rw [one_div, inv_pow, div_inv_eq_mul]
  have hs : π * (1 / (d : ℝ)) * y = π * y / d := by ring
  simp only [perOp, residualR, e, hs]
  ring

variable {d : ℕ} [NeZero (d * d)]

/-- The `j`-th entry of `oscQ d v_d − Λ_d v_d` is `∑' k, R h (x_j + k d)`. -/
theorem residual_entry (hd : 1 ≤ d)
    (hsU : ∀ x : ℝ, Summable (fun k : ℤ => quasiU (1 / (d : ℝ)) (x + k * d)))
    (hsR : ∀ x : ℝ, Summable (fun k : ℤ => residualR (1 / (d : ℝ)) (x + k * d))) (j : ZMod (d * d)) :
    residualVec d j = ((∑' k : ℤ, residualR (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d) : ℝ) : ℂ) := by
  have hq : quasiV d = fun i => ((periodize d (quasiU (1 / (d : ℝ))) i : ℝ) : ℂ) := rfl
  have hsum : ∑' k : ℤ, perOp d (quasiU (1 / (d : ℝ))) ((j.val : ℝ) / d + k * d) =
      ∑' k : ℤ, residualR (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d) +
        (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) * periodize d (quasiU (1 / (d : ℝ))) j := by
    simp only [perOp_quasiU]
    exact ((hsR ((j.val : ℝ) / d)).hasSum.add
      ((hsU ((j.val : ℝ) / d)).hasSum.mul_left (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2))).tsum_eq
  unfold residualVec
  simp only [hq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [oscQ_periodize hd (quasiU (1 / (d : ℝ))) hsU j, hsum, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- **L3e6 / L3.** `sampledNorm d (oscQ d v_d − Λ_d v_d) ≤ C h⁴` for all `d ≥ 1`. -/
theorem oscillator_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], 1 ≤ d →
      sampledNorm d (oscQ d (quasiV d) - (((2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2 : ℝ)) : ℂ) • quasiV d)
        ≤ C * (1 / (d : ℝ)) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := pointwise_residual
  obtain ⟨A, hA0, hA⟩ := quasiU_gauss_bound
  have hK : 0 ≤ sampledConst := by unfold sampledConst; positivity
  refine ⟨Real.sqrt sampledConst * C, mul_nonneg (Real.sqrt_nonneg _) hC0, ?_⟩
  intro d _ hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hh0 : 0 < 1 / (d : ℝ) := div_pos one_pos hd0
  have hh1 : 1 / (d : ℝ) ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hdR
      | exact (div_le_one hd0).mpr hdR
  have hB0 : 0 ≤ C * (1 / (d : ℝ)) ^ 4 := mul_nonneg hC0 (by positivity)
  have hR : ∀ y, |residualR (1 / (d : ℝ)) y| ≤ C * (1 / (d : ℝ)) ^ 4 * Real.exp (-y ^ 2) :=
    fun y => hC _ y hh0 hh1
  have hsU : ∀ x : ℝ, Summable (fun k : ℤ => quasiU (1 / (d : ℝ)) (x + k * d)) :=
    summable_shift_of_gauss hdR hA0 (fun y => hA _ y hh0.le hh1)
  have hsR : ∀ x : ℝ, Summable (fun k : ℤ => residualR (1 / (d : ℝ)) (x + k * d)) :=
    summable_shift_of_gauss hdR hB0 hR
  have hsA : ∀ x : ℝ, Summable (fun k : ℤ => |residualR (1 / (d : ℝ)) (x + k * d)|) :=
    summable_shift_of_gauss (g := fun y => |residualR (1 / (d : ℝ)) y|) hdR hB0
      (fun y => by simp only [abs_abs]; exact hR y)
  have hnorm : ∀ j : ZMod (d * d),
      ‖residualVec d j‖ ≤ ∑' k : ℤ, |residualR (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d)| := by
    intro j
    rw [residual_entry hd hsU hsR j, Complex.norm_real, Real.norm_eq_abs]
    have H := norm_tsum_le_tsum_norm (f := fun k : ℤ => residualR (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d))
      (by simpa only [Real.norm_eq_abs] using hsA ((j.val : ℝ) / d))
    simpa only [Real.norm_eq_abs] using H
  have hX : 1 / (d : ℝ) * ∑ j : ZMod (d * d), ‖residualVec d j‖ ^ 2 ≤
      sampledConst * (C * (1 / (d : ℝ)) ^ 4) ^ 2 := by
    calc 1 / (d : ℝ) * ∑ j : ZMod (d * d), ‖residualVec d j‖ ^ 2
        ≤ 1 / (d : ℝ) * ∑ j : ZMod (d * d),
            (∑' k : ℤ, |residualR (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d)|) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hh0.le
          apply Finset.sum_le_sum
          intro j _
          have h1 := hnorm j
          have h2 := norm_nonneg (residualVec d j)
          nlinarith
      _ ≤ sampledConst * (C * (1 / (d : ℝ)) ^ 4) ^ 2 := sampled_gauss_sum hd hR
  show sampledNorm d (residualVec d) ≤ Real.sqrt sampledConst * C * (1 / (d : ℝ)) ^ 4
  unfold sampledNorm
  have hpos : 0 ≤ Real.sqrt sampledConst * C * (1 / (d : ℝ)) ^ 4 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC0) (by positivity)
  have hsq : (Real.sqrt sampledConst * C * (1 / (d : ℝ)) ^ 4) ^ 2 =
      sampledConst * (C * (1 / (d : ℝ)) ^ 4) ^ 2 := by
    rw [show (Real.sqrt sampledConst * C * (1 / (d : ℝ)) ^ 4) ^ 2 =
      Real.sqrt sampledConst ^ 2 * (C * (1 / (d : ℝ)) ^ 4) ^ 2 by ring, Real.sq_sqrt hK]
  calc Real.sqrt (1 / (d : ℝ) * ∑ j : ZMod (d * d), ‖residualVec d j‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt sampledConst * C * (1 / (d : ℝ)) ^ 4) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hsq]
        exact hX
    _ = Real.sqrt sampledConst * C * (1 / (d : ℝ)) ^ 4 := Real.sqrt_sq hpos

end BLT

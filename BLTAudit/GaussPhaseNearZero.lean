module

public import BLTAudit.GaussLinearNearZero
public import BLTAudit.PhasePerturbation

@[expose] public section

/-!
# H15. The Gaussian phase near its zero: the bound `|R_*(z)| ≤ C r` of (U6)

Paper §3.2, proof of Proposition 3.1: near the zero `z₀` of `F = Zφ`, with `a = ∂ₓF(z₀)`,
`e^{iα} = a/|a|` and `V(z) = z/|z|`, `e^{−iα} F(z₀ + z)/|F(z₀ + z)| = V(z) + R_*(z)` with
`|R_*(z)| ≤ C r` (U6). This file proves that bound in the variable of H6: `z = y − x i`,
`z₀ = zakZeroPt = 1/2 − (1/2) i`, `θ z = jacobiTheta₂ z i`, `gaussZak x y = gauss x · θ (y − x i)`,
and `ph w = w/|w|`.

* `norm_sub_le_of_hasDerivAt`: a function with derivative `g'` at `c` has
  `‖g z − g c‖ ≤ (‖g'‖ + 1) ‖z − c‖` near `c`;
* `thetaI_taylor_near_zero`: there are `ρ > 0`, `M ≥ 0` with
  `‖θ z − (z − z₀) θ'(z₀)‖ ≤ M ‖z − z₀‖²` for `‖z − z₀‖ < ρ` (second-order Taylor bound; `θ` is entire,
  so `dslope θ z₀` is differentiable at `z₀` by Mathlib's `Complex.differentiableOn_dslope`);
* `norm_ph_sub_ph_linear_le`: if `‖a − w A‖ ≤ M ‖w‖²`, `A ≠ 0`, `w ≠ 0`, then
  `‖ph a − ph A · ph w‖ ≤ (2M/‖A‖) ‖w‖` (from `norm_ph_sub_ph_le` of H11);
* `gaussKappa = ph (θ'(z₀))`, `norm_gaussKappa`, and `ph_thetaI_near_zero`: there are `ρ > 0`, `K ≥ 0`
  with `‖ph (θ z) − gaussKappa · ph (z − z₀)‖ ≤ K ‖z − z₀‖` for `0 < ‖z − z₀‖ < ρ`;
* `gaussPhase_near_zero` (item H15): there are a unimodular `κ`, `ρ > 0`, `K ≥ 0` with
  `‖ph (gaussZak x y) − κ · ph ((y − x i) − z₀)‖ ≤ K ‖(y − x i) − z₀‖` for `0 < ‖(y − x i) − z₀‖ < ρ`;
* `gaussKappa_eq_neg_I`: `κ = −i` exactly (`zakA0 = gauss (1/2) · θ'(z₀) · (−i)` is real and negative,
  `zakA0_im`, `zakA0_re_neg` of C5), and `gaussPhase_near_zero_neg_I`, the same bound with `κ = −i`.

Constant and orientation, checked numerically before the proof: `θ'(z₀) ≈ −6.24799 i`, so `κ = −i`,
and the orientation is `V` itself, not its conjugate. On circles `‖z − z₀‖ = r` the maximum of
`‖ph F − (−i) ph (z − z₀)‖ / r` is `3.151, 3.144, 3.142, 3.1416` at `r = 0.2, 0.1, 0.05, 0.01`
(it tends to `π = |θ''(z₀)/(2θ'(z₀))|`); with the conjugate of `ph (z − z₀)` it is `2/r`. In the
paper's variable `s + i t = (x − 1/2) + i (y − 1/2) = i · ((y − x i) − z₀)` this reads `e^{iα} = −1`,
which agrees with `a = zakA0 < 0`.

What this file does NOT prove: the gradient bound `|∇R_*| ≤ C` of (U6); any statement about the
grid, `d`, the edge sums (U7)–(U10) or the Zak energy; hence not (3.3)/(U4), not [HV], [HV₂] or
[HW], and nothing toward [HL], Theorem 4.1 or Theorem 1.1. The radius `ρ` and the constant `K` are
not explicit.
-/

noncomputable section

open Filter Topology Asymptotics

namespace BLT

/-- Near a point of differentiability, `‖g z − g c‖ ≤ (‖g'‖ + 1) ‖z − c‖`. -/
theorem norm_sub_le_of_hasDerivAt {g : ℂ → ℂ} {g' c : ℂ} (h : HasDerivAt g g' c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, ‖z - c‖ < ρ → ‖g z - g c‖ ≤ (‖g'‖ + 1) * ‖z - c‖ := by
  have ho := hasDerivAt_iff_isLittleO.mp h
  have hev := ho.def one_pos
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  have hd : dist z c < ρ := by rwa [dist_eq_norm]
  have h1 := hball hd
  beta_reduce at h1
  rw [one_mul, smul_eq_mul] at h1
  have h2 := norm_add_le (g z - g c - (z - c) * g') ((z - c) * g')
  rw [sub_add_cancel, norm_mul] at h2
  linarith [h1, h2]

/-- `θ` is entire. -/
theorem differentiable_thetaI : Differentiable ℂ thetaI := fun z =>
  (hasDerivAt_thetaI z).differentiableAt

/-- `θ z = (z − z₀) · dslope θ z₀ z`, because `θ z₀ = 0`. -/
theorem thetaI_eq_sub_mul_dslope (z : ℂ) :
    thetaI z = (z - zakZeroPt) * dslope thetaI zakZeroPt z := by
  have h := sub_smul_dslope thetaI zakZeroPt z
  rw [thetaI_zakZeroPt, sub_zero, smul_eq_mul] at h
  exact h.symm

theorem dslope_thetaI_zakZeroPt :
    dslope thetaI zakZeroPt zakZeroPt = jacobiTheta₂' zakZeroPt Complex.I := by
  rw [dslope_same]
  exact (hasDerivAt_thetaI zakZeroPt).deriv

theorem differentiableAt_dslope_thetaI :
    DifferentiableAt ℂ (dslope thetaI zakZeroPt) zakZeroPt := by
  have hu : (Set.univ : Set ℂ) ∈ 𝓝 zakZeroPt := Filter.univ_mem
  have hd : DifferentiableOn ℂ thetaI Set.univ := differentiable_thetaI.differentiableOn
  exact ((Complex.differentiableOn_dslope hu).mpr hd).differentiableAt hu

/-- Second-order Taylor bound of `θ` at its zero. -/
theorem thetaI_taylor_near_zero :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z - zakZeroPt‖ < ρ →
      ‖thetaI z - (z - zakZeroPt) * jacobiTheta₂' zakZeroPt Complex.I‖ ≤
        M * ‖z - zakZeroPt‖ ^ 2 := by
  obtain ⟨ρ, hρ, hlip⟩ := norm_sub_le_of_hasDerivAt differentiableAt_dslope_thetaI.hasDerivAt
  refine ⟨ρ, hρ, ‖deriv (dslope thetaI zakZeroPt) zakZeroPt‖ + 1,
    add_nonneg (norm_nonneg _) zero_le_one, fun z hz => ?_⟩
  have h1 := hlip z hz
  rw [dslope_thetaI_zakZeroPt] at h1
  have e : thetaI z - (z - zakZeroPt) * jacobiTheta₂' zakZeroPt Complex.I =
      (z - zakZeroPt) * (dslope thetaI zakZeroPt z - jacobiTheta₂' zakZeroPt Complex.I) := by
    rw [thetaI_eq_sub_mul_dslope z]
    ring
  rw [e, norm_mul]
  calc ‖z - zakZeroPt‖ * ‖dslope thetaI zakZeroPt z - jacobiTheta₂' zakZeroPt Complex.I‖
      ≤ ‖z - zakZeroPt‖ *
          ((‖deriv (dslope thetaI zakZeroPt) zakZeroPt‖ + 1) * ‖z - zakZeroPt‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (‖deriv (dslope thetaI zakZeroPt) zakZeroPt‖ + 1) * ‖z - zakZeroPt‖ ^ 2 := by ring

/-- Phase of a quantity with a simple zero: `‖ph a − ph A · ph w‖ ≤ (2M/‖A‖) ‖w‖` if
`‖a − w A‖ ≤ M ‖w‖²`. -/
theorem norm_ph_sub_ph_linear_le {a w A : ℂ} {M : ℝ} (hA : A ≠ 0) (hw : w ≠ 0)
    (h : ‖a - w * A‖ ≤ M * ‖w‖ ^ 2) : ‖ph a - ph A * ph w‖ ≤ 2 * M / ‖A‖ * ‖w‖ := by
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : ‖ph a - ph (w * A)‖ ≤ 2 * ‖a - w * A‖ / ‖w * A‖ :=
    norm_ph_sub_ph_le (mul_ne_zero hw hA)
  have hphb : ph (w * A) = ph A * ph w := (ph_mul w A).trans (mul_comm _ _)
  have hbn : ‖w * A‖ = ‖w‖ * ‖A‖ := norm_mul _ _
  rw [hphb, hbn] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (mul_pos hwpos hApos)]
  have e : 2 * M / ‖A‖ * ‖w‖ * (‖w‖ * ‖A‖) = 2 * (M * ‖w‖ ^ 2) * (‖A‖ / ‖A‖) := by ring
  rw [e, div_self hApos.ne', mul_one]
  linarith

/-- `ph` of a positive real is `1`. -/
theorem ph_ofReal_of_pos {t : ℝ} (ht : 0 < t) : ph ((t : ℝ) : ℂ) = 1 := by
  unfold ph
  rw [Complex.norm_of_nonneg ht.le]
  exact div_self (Complex.ofReal_ne_zero.mpr ht.ne')

/-- `ph (gaussZak x y) = ph (θ (y − x i))`: the Gaussian prefactor is positive. -/
theorem ph_gaussZak (x y : ℝ) :
    ph (gaussZak x y) = ph (thetaI ((y : ℂ) - (x : ℂ) * Complex.I)) := by
  rw [gaussZak_eq_gauss_mul_thetaI, ph_mul, ph_ofReal_of_pos (gauss_pos x), one_mul]

/-- `κ = ph (θ'(z₀))`, the unimodular constant of the Gaussian phase at its zero; it equals `−i`
(`gaussKappa_eq_neg_I`). -/
def gaussKappa : ℂ := ph (jacobiTheta₂' zakZeroPt Complex.I)

theorem norm_gaussKappa : ‖gaussKappa‖ = 1 := by
  unfold gaussKappa
  exact norm_ph thetaI'_zakZeroPt_ne_zero

/-- The phase of `θ` near its zero is `κ · ph (z − z₀)` up to `O(‖z − z₀‖)`. -/
theorem ph_thetaI_near_zero :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 < ‖z - zakZeroPt‖ → ‖z - zakZeroPt‖ < ρ →
      ‖ph (thetaI z) - gaussKappa * ph (z - zakZeroPt)‖ ≤ K * ‖z - zakZeroPt‖ := by
  unfold gaussKappa
  obtain ⟨ρ, hρ, M, hM, hT⟩ := thetaI_taylor_near_zero
  refine ⟨ρ, hρ, 2 * M / ‖jacobiTheta₂' zakZeroPt Complex.I‖,
    div_nonneg (mul_nonneg zero_le_two hM) (norm_nonneg _), fun z hz0 hz => ?_⟩
  exact norm_ph_sub_ph_linear_le thetaI'_zakZeroPt_ne_zero (norm_pos_iff.mp hz0) (hT z hz)

/-- **H15.** The Gaussian phase near the zero: with `z = y − x i`, `ph (gaussZak x y)` is
`κ · ph (z − z₀)` up to `K ‖z − z₀‖`, for a unimodular constant `κ`. -/
theorem gaussPhase_near_zero :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ,
      0 < ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ →
      ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ < ρ →
      ‖ph (gaussZak x y) - κ * ph (((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt)‖ ≤
        K * ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ := by
  obtain ⟨ρ, hρ, K, hK, h⟩ := ph_thetaI_near_zero
  refine ⟨gaussKappa, norm_gaussKappa, ρ, hρ, K, hK, fun x y h0 h1 => ?_⟩
  rw [ph_gaussZak]
  exact h _ h0 h1

/-! ### The constant is `−i` -/

/-- `zakA0` is real: it is the sum of a series of real numbers (C5b). -/
theorem zakA0_im : zakA0.im = 0 := by
  have h := Complex.hasSum_im hasSum_zakA0_nat
  have h0 : HasSum (fun _ : ℕ => (0 : ℝ)) zakA0.im := by
    first
      | simpa only [Complex.ofReal_im] using h
      | simpa using h
  exact h0.unique hasSum_zero

theorem zakA0_eq_ofReal : zakA0 = ((zakA0.re : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    exact zakA0_im

/-- `ph` of a negative real is `−1`. -/
theorem ph_ofReal_of_neg {t : ℝ} (ht : t < 0) : ph ((t : ℝ) : ℂ) = -1 := by
  have h : ((t : ℝ) : ℂ) = ((-t : ℝ) : ℂ) * (-1) := by
    rw [Complex.ofReal_neg]
    ring
  rw [h, ph_mul, ph_ofReal_of_pos (neg_pos.mpr ht), one_mul]
  unfold ph
  rw [norm_neg, norm_one, Complex.ofReal_one, div_one]

theorem ph_neg_I : ph (-Complex.I) = -Complex.I := by
  unfold ph
  rw [norm_neg, Complex.norm_I, Complex.ofReal_one, div_one]

theorem ph_zakA0 : ph zakA0 = -1 := by
  have h := ph_ofReal_of_neg zakA0_re_neg
  rwa [← zakA0_eq_ofReal] at h

/-- The unimodular constant of H15 is `−i`. -/
theorem gaussKappa_eq_neg_I : gaussKappa = -Complex.I := by
  have e : zakA0 = ((gauss (1 / 2) : ℝ) : ℂ) *
      (jacobiTheta₂' zakZeroPt Complex.I * (-Complex.I)) := rfl
  have h : ph zakA0 = ph (jacobiTheta₂' zakZeroPt Complex.I) * (-Complex.I) := by
    rw [e, ph_mul, ph_mul, ph_ofReal_of_pos (gauss_pos _), one_mul, ph_neg_I]
  rw [ph_zakA0] at h
  unfold gaussKappa
  linear_combination (-Complex.I) * h + ph (jacobiTheta₂' zakZeroPt Complex.I) * Complex.I_sq

/-- **H15 with the explicit constant.** `ph (gaussZak x y) = −i · ph (z − z₀) + O(‖z − z₀‖)`. -/
theorem gaussPhase_near_zero_neg_I :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ,
      0 < ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ →
      ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ < ρ →
      ‖ph (gaussZak x y) - -Complex.I * ph (((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt)‖ ≤
        K * ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ := by
  obtain ⟨ρ, hρ, K, hK, h⟩ := ph_thetaI_near_zero
  refine ⟨ρ, hρ, K, hK, fun x y h0 h1 => ?_⟩
  rw [ph_gaussZak, ← gaussKappa_eq_neg_I]
  exact h _ h0 h1

end BLT

end

module

public import BLTAudit.Basic
public import BLTAudit.QuasimodePositive
public import BLTAudit.SampledNormLower
public import BLTAudit.OscillatorResidual
public import BLTAudit.OscillatorReal
public import BLTAudit.OscillatorUpper

@[expose] public section

/-!
# L5b1. The normalized quasimode in real form

With `h = 1/d`, `u = quasiU h = oscPhi + h² quasiPsi` (L3e3c), `Λ_d = 2π − π² h²/2`, the real operator `oscQR d` (L4e1) and
`perVec d f = (S_d f (j))_j` (L4e2), this file defines `quasiVR d = perVec d u`, the real vector of `quasiV d` (L3e6), and
`quasiWR d = ‖quasiVR d‖⁻¹ • quasiVR d`, and proves:

* `quasiU_ge_half`: `oscPhi y / 2 ≤ quasiU h y` for `0 ≤ h ≤ 1` (from `quasiQ_ge`, L2a, and `π ≤ 4`);
* `quasiU_le_periodize`: `u (x_j) ≤ S_d u (j)` at the nodes (all terms of the series are positive);
* `sampled_norm_quasiU_ge`: `(e^{−π}/2)² ≤ h ∑_j (S_d u (j))²` for `d ≥ 1` (the `d` nodes in `[0, 1]`, `block_sum_sq_ge` of L4d2);
* `quasiV_residual_entry`: the `j`-th entry of `oscQ d (quasiV d) − Λ_d quasiV d` is the real number
  `(oscQR d (quasiVR d) − Λ_d quasiVR d) j` (`gStd_ofReal`, D4a, and `oscQR_apply`, L4e1);
* `quasimode_real`: there is `C ≥ 0` with `‖quasiWR d‖ = 1` and `‖oscQR d (quasiWR d) − Λ_d • quasiWR d‖ ≤ C h⁴` for every
  `d ≥ 1` (the item asks for `d ≥ D`; here `D = 1`), with `C = 2 e^{π} C₀`, `C₀` the constant of `oscillator_residual` (L3e6).

Route: `oscillator_residual` bounds `h ‖R‖²` by `(C₀ h⁴)²` for `R = oscQR d v − Λ_d v`, `v = quasiVR d` (the factor `√h` of
`sampledNorm` is the same in numerator and denominator), and `h ‖v‖² ≥ (e^{−π}/2)²`, so `‖R‖ ≤ (C₀ / (e^{−π}/2)) h⁴ ‖v‖`.

What this file does NOT prove: the approximation of the lowest eigenvector (L5b2, L5b3), the gap or the lower limits
(L4g, L4h2), [HA] (L6), and nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real Finset

/-- The real vector `j ↦ S_d (quasiU (1/d)) (j)` of `quasiV d`. -/
def quasiVR (d : ℕ) : EuclideanSpace ℝ (ZMod (d * d)) := perVec d (quasiU (1 / (d : ℝ)))

/-- The normalized quasimode `w_d = ‖quasiVR d‖⁻¹ • quasiVR d`. -/
def quasiWR (d : ℕ) [NeZero (d * d)] : EuclideanSpace ℝ (ZMod (d * d)) := ‖quasiVR d‖⁻¹ • quasiVR d

/-- `φ / 2 ≤ φ + h² ψ` for `0 ≤ h ≤ 1`. -/
theorem quasiU_ge_half {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (y : ℝ) : oscPhi y / 2 ≤ quasiU h y := by
  have e : quasiU h y = oscPhi y * (1 + h ^ 2 * quasiQ y) := by
    unfold quasiU quasiPsi
    ring
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have hq := quasiQ_ge y
  have k1 : h ^ 2 * (-(π / 16)) ≤ h ^ 2 * quasiQ y := mul_le_mul_of_nonneg_left hq (sq_nonneg h)
  have k2 : -(π / 16) ≤ h ^ 2 * (-(π / 16)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh2) Real.pi_pos.le]
  have k3 : (1 : ℝ) / 2 ≤ 1 + h ^ 2 * quasiQ y := by linarith [Real.pi_le_four]
  have hφ : 0 < oscPhi y := Real.exp_pos _
  rw [e]
  have := mul_le_mul_of_nonneg_left k3 hφ.le
  linarith

/-- `u (x_j) ≤ S_d u (j)` at the node `j = n`, `u = quasiU (1/d)`. -/
theorem quasiU_le_periodize {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (hn : n < d * d) :
    quasiU (1 / (d : ℝ)) ((n : ℝ) / d) ≤ periodize d (quasiU (1 / (d : ℝ))) (n : ZMod (d * d)) := by
  obtain ⟨A, hA0, hA⟩ := quasiU_gauss_bound
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hh0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hh1 : 1 / (d : ℝ) ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hdR
      | exact (div_le_one hd0).mpr hdR
  have hs := summable_shift_of_gauss hdR hA0 (fun y => hA _ y hh0 hh1) ((n : ℝ) / d)
  unfold periodize
  rw [ZMod.val_cast_of_lt hn]
  have hpos : ∀ y, 0 ≤ quasiU (1 / (d : ℝ)) y := fun y => by
    have h1 : 0 < oscPhi y := Real.exp_pos _
    linarith [quasiU_ge_half hh0 hh1 y]
  have h := hs.le_tsum 0 (fun k _ => hpos _)
  simpa using h

/-- `h ∑_j (S_d u (j))² ≥ (e^{−π}/2)²` for `d ≥ 1`, `u = quasiU (1/d)`. -/
theorem sampled_norm_quasiU_ge {d : ℕ} [NeZero (d * d)] (hd : 1 ≤ d) :
    (Real.exp (-π) / 2) ^ 2 ≤ 1 / (d : ℝ) * ∑ j : ZMod (d * d), periodize d (quasiU (1 / (d : ℝ))) j ^ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdd := Nat.le_mul_self d
  have hh0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hh1 : 1 / (d : ℝ) ≤ 1 := by
    first
      | exact (div_le_one₀ hdpos).mpr (by exact_mod_cast hd)
      | exact (div_le_one hdpos).mpr (by exact_mod_cast hd)
  refine block_sum_sq_ge (by omega) 0 (by omega) _ (by positivity) (fun i hi => ?_)
  have hn : 0 * d + i < d * d := by omega
  have hx0 : (0 : ℝ) ≤ ((0 * d + i : ℕ) : ℝ) / d := by positivity
  have hx1 : ((0 * d + i : ℕ) : ℝ) / d ≤ 1 := by
    first | rw [div_le_one hdpos] | rw [div_le_one₀ hdpos]
    exact_mod_cast (by omega : 0 * d + i ≤ d)
  have hx2 : (((0 * d + i : ℕ) : ℝ) / d) ^ 2 ≤ 1 := by nlinarith
  have hφ : Real.exp (-π) ≤ oscPhi (((0 * d + i : ℕ) : ℝ) / d) := by
    unfold oscPhi
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hU := quasiU_ge_half hh0 hh1 (((0 * d + i : ℕ) : ℝ) / d)
  have hP := quasiU_le_periodize hd _ hn
  exact le_trans (le_trans (by linarith) hP) (le_abs_self _)

/-- The entries of the complex residual of L3e6 are the real entries of `oscQR d v − Λ_d v`. -/
theorem quasiV_residual_entry (d : ℕ) [NeZero (d * d)] (j : ZMod (d * d)) :
    (oscQ d (quasiV d) - (((2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2 : ℝ)) : ℂ) • quasiV d) j =
      (((oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d) j : ℝ) : ℂ) := by
  have hq : quasiV d = fun i => ((quasiVR d i : ℝ) : ℂ) := rfl
  have hg : gStd (fun i => ((quasiVR d i : ℝ) : ℂ)) j = ((gStdR (fun i => quasiVR d i) j : ℝ) : ℂ) :=
    gStd_ofReal (fun i => quasiVR d i) j
  rw [hq]
  simp only [oscQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply, oscQR_apply, hg]
  push_cast
  ring

/-- **L5b1.** `‖w_d‖ = 1` and `‖oscQR d w_d − Λ_d w_d‖ ≤ C h⁴` for every `d ≥ 1`. -/
theorem quasimode_real :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], 1 ≤ d →
      ‖quasiWR d‖ = 1 ∧
        ‖oscQR d (quasiWR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiWR d‖ ≤ C * (1 / (d : ℝ)) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := oscillator_residual
  have hm : 0 < Real.exp (-π) / 2 := by positivity
  refine ⟨C / (Real.exp (-π) / 2), div_nonneg hC0 hm.le, fun d _ hd => ?_⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hh : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hE : 0 ≤ C * (1 / (d : ℝ)) ^ 4 := mul_nonneg hC0 (by positivity)
  have hres := hC d hd
  have hsum : ∑ j : ZMod (d * d),
      ‖(oscQ d (quasiV d) - (((2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2 : ℝ)) : ℂ) • quasiV d) j‖ ^ 2 =
        ‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    refine sum_congr rfl (fun j _ => ?_)
    rw [quasiV_residual_entry, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold sampledNorm at hres
  rw [hsum] at hres
  have hX : 1 / (d : ℝ) * ‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖ ^ 2 ≤
      (C * (1 / (d : ℝ)) ^ 4) ^ 2 := by
    calc 1 / (d : ℝ) * ‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖ ^ 2
        = (Real.sqrt (1 / (d : ℝ) *
            ‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖ ^ 2)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ (C * (1 / (d : ℝ)) ^ 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hres 2
  have hY : (Real.exp (-π) / 2) ^ 2 ≤ 1 / (d : ℝ) * ‖quasiVR d‖ ^ 2 := by
    have e : ∑ j : ZMod (d * d), quasiVR d j ^ 2 =
        ∑ j : ZMod (d * d), periodize d (quasiU (1 / (d : ℝ))) j ^ 2 := rfl
    rw [norm_sq_eq_sum_sq, e]
    exact sampled_norm_quasiU_ge hd
  have hvpos : 0 < ‖quasiVR d‖ := by
    rcases (norm_nonneg (quasiVR d)).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hY
      have hm2 : 0 < (Real.exp (-π) / 2) ^ 2 := by positivity
      nlinarith
  have k1 : 1 / (d : ℝ) *
      (‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖ ^ 2 * (Real.exp (-π) / 2) ^ 2) ≤
      1 / (d : ℝ) * ((C * (1 / (d : ℝ)) ^ 4) ^ 2 * ‖quasiVR d‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hX (sq_nonneg (Real.exp (-π) / 2)),
      mul_le_mul_of_nonneg_left hY (sq_nonneg (C * (1 / (d : ℝ)) ^ 4))]
  have k2 := le_of_mul_le_mul_left k1 hh
  have k3 : ‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖ * (Real.exp (-π) / 2) ≤
      C * (1 / (d : ℝ)) ^ 4 * ‖quasiVR d‖ := by
    nlinarith [mul_nonneg hE (norm_nonneg (quasiVR d)),
      mul_nonneg (norm_nonneg (oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d)) hm.le]
  have k4 : ‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖ ≤
      ‖quasiVR d‖ * (C / (Real.exp (-π) / 2) * (1 / (d : ℝ)) ^ 4) := by
    calc _ ≤ C * (1 / (d : ℝ)) ^ 4 * ‖quasiVR d‖ / (Real.exp (-π) / 2) := (le_div_iff₀ hm).mpr k3
      _ = ‖quasiVR d‖ * (C / (Real.exp (-π) / 2) * (1 / (d : ℝ)) ^ 4) := by ring
  have hw : oscQR d (quasiWR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiWR d =
      ‖quasiVR d‖⁻¹ • (oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d) := by
    unfold quasiWR
    rw [map_smul, smul_sub, smul_comm (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) ‖quasiVR d‖⁻¹ (quasiVR d)]
  refine ⟨?_, ?_⟩
  · unfold quasiWR
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  · rw [hw, norm_smul, norm_inv, norm_norm]
    calc ‖quasiVR d‖⁻¹ * ‖oscQR d (quasiVR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • quasiVR d‖
        ≤ ‖quasiVR d‖⁻¹ * (‖quasiVR d‖ * (C / (Real.exp (-π) / 2) * (1 / (d : ℝ)) ^ 4)) :=
          mul_le_mul_of_nonneg_left k4 (inv_nonneg.mpr (norm_nonneg _))
      _ = C / (Real.exp (-π) / 2) * (1 / (d : ℝ)) ^ 4 := inv_mul_cancel_left₀ hvpos.ne' _

end BLT

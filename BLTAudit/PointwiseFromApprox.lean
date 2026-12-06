module

public import BLTAudit.Basic
public import BLTAudit.PhasePerturbation
public import BLTAudit.GaussLinearGlobal
public import BLTAudit.NonvanishFromApprox
public import BLTAudit.PhaseL2FromPointwise

@[expose] public section

/-!
# L1. [HWpt] from the uniform Zak approximation [HA] and [HZ]

Paper §3.2–§3.3, (3.4) and (U12): once `c_d⁻¹ 𝒵_d b_d` is `O(h²)`-close to the samples of `F` and
`|F|` grows linearly away from its zero, the phases are close with the `1/r` profile. With `h = 1/d`,
`a = c_d⁻¹ · d · zak g_d q r`, `b = F (r/d, (−q)/d)` and `ρ = ‖gridPt q r − z₀‖` (`z₀ = zakZeroPt`),
proved here:

* `norm_ph_sub_mul_ph_le`: for `c_d ≠ 0`, `n ≠ 0`, `‖c_d⁻¹ (n z) − b‖ ≤ ε` and `0 < m ≤ ‖b‖`,
  `‖ph z − ph c_d · ph b‖ ≤ 2 ε / m` (`ph_mul`, `ph_natCast_mul`, `norm_ph_sub_ph_le_of_approx` of
  H11; `ph c_d · ph c_d⁻¹ = ph 1 = 1`);
* `pointwisePhaseHyp_of_approx` (item L1): assuming `GaussZeroUnique` ([HZ], H2) and
  `ZakApproxHyp C` ([HA], H10), `PointwisePhaseHyp (2 C / c)` ([HWpt], H17) holds, where `c > 0` is
  the constant of the linear bound `c ‖(y − x i) − z₀‖ ≤ ‖F (x, y)‖` of `gaussZak_ge_linear` (H7);
  the threshold `D` is that of [HA] and `u₀ = ph c_d`. On the grid `‖b‖ ≥ c ρ` (H7 at
  `x = r/d`, `y = (−q)/d`, the point `gridPt q r`) and `ρ ≥ 1/(2d) > 0` for odd `d`
  (`odd_grid_norm_sub_zakZeroPt` of H9), so `‖ph a − ph b‖ ≤ 2 (C h²) / (c ρ)`, and
  `gaussPhase d q r = ph b` by definition;
* `transferHyp_of_approx`: [HZ], [HA] and [HV₂] give `TransferHyp C₁ (698 K²)` (H14) for some `K`
  (namely `K = 2 C / c`), by `transferHyp_of_pointwise` of H17;
* `main_odd_of_approx`: the conclusion of `main_odd_reduced` (H14) with `C = 698 K²`, from [HZ],
  [HA], [HV₂] and [HLζ] alone: [HW] and [HWpt] are no longer hypotheses.

The dyadic sum is not redone: `phase_l2_of_pointwise` (H17) already turns [HWpt] into [HW].

What this file does NOT prove: [HA] itself (spectral convergence, the corrected approximate ground
state and the boundedness of the Zak transform of `ψ`: items L2–L6), [HZ] (section K), [HV₂] (J4)
or [HLζ] (section M). These remain named hypotheses, so neither Theorem 1.1 nor Theorem 4.1 is
proved here unconditionally.
-/

noncomputable section

open scoped Real

namespace BLT

/-- **L1, the pointwise step.** If `‖c⁻¹ (n z) − b‖ ≤ ε` with `c ≠ 0`, `n ≠ 0`, and `0 < m ≤ ‖b‖`,
then `‖ph z − ph c · ph b‖ ≤ 2 ε / m`. -/
theorem norm_ph_sub_mul_ph_le {cd z b : ℂ} {n : ℕ} {ε m : ℝ} (hcd : cd ≠ 0) (hn : n ≠ 0)
    (hab : ‖cd⁻¹ * ((n : ℂ) * z) - b‖ ≤ ε) (hm : 0 < m) (hmb : m ≤ ‖b‖) :
    ‖ph z - ph cd * ph b‖ ≤ 2 * ε / m := by
  have hph := norm_ph_sub_ph_le_of_approx hab hm hmb
  have hpha : ph (cd⁻¹ * ((n : ℂ) * z)) = ph cd⁻¹ * ph z := by
    rw [ph_mul, ph_natCast_mul hn]
  have h1 : ph (1 : ℂ) = 1 := by
    unfold ph
    first
      | (rw [norm_one, Complex.ofReal_one, div_one])
      | simp
  have hinv : ph cd * ph cd⁻¹ = 1 := by
    rw [← ph_mul, mul_inv_cancel₀ hcd, h1]
  have key : ph z - ph cd * ph b = ph cd * (ph (cd⁻¹ * ((n : ℂ) * z)) - ph b) := by
    rw [hpha]
    first
      | linear_combination (-ph z) * hinv
      | (rw [mul_sub, ← mul_assoc, hinv, one_mul])
  rw [key, norm_mul, norm_ph hcd, one_mul]
  exact hph

/-- **L1.** `[HZ]` and `[HA]` give `[HWpt]`: `PointwisePhaseHyp (2 C / c)`, where `c > 0` is the
constant obtained from `gaussZak_ge_linear hz` (H7). -/
theorem pointwisePhaseHyp_of_approx (hz : GaussZeroUnique) {C : ℝ} (HA : ZakApproxHyp C) :
    ∃ c : ℝ, 0 < c ∧ PointwisePhaseHyp (2 * C / c) := by
  obtain ⟨c, hc, hlin⟩ := gaussZak_ge_linear hz
  obtain ⟨D, hD⟩ := HA.approx
  refine ⟨c, hc, ?_⟩
  unfold PointwisePhaseHyp
  refine ⟨D, fun d _ hd hodd => ?_⟩
  obtain ⟨cd, hcd, happ⟩ := hD d hd hodd
  refine ⟨ph cd, norm_ph hcd, fun q r => ?_⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hx : (r.val : ℝ) / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hdpos.le, (val_div_lt_one r).le⟩
  have hy : ((-q).val : ℝ) / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hdpos.le, (val_div_lt_one (-q)).le⟩
  -- `‖b‖ ≥ c ρ` (H7 at the grid point) and `ρ ≥ 1/(2d) > 0` (H9)
  have hb : c * ‖gridPt q r - zakZeroPt‖ ≤
      ‖gaussZak ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ))‖ := hlin _ _ hx hy
  have hρ : 0 < ‖gridPt q r - zakZeroPt‖ :=
    lt_of_lt_of_le (one_div_pos.mpr (mul_pos two_pos hdpos))
      (one_div_two_mul_le_norm_gridPt hodd q r)
  have hstep := norm_ph_sub_mul_ph_le hcd (NeZero.ne d) (happ q r) (mul_pos hc hρ) hb
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hρ0 : ‖gridPt q r - zakZeroPt‖ ≠ 0 := hρ.ne'
  have e : 2 * (C / (d : ℝ) ^ 2) / (c * ‖gridPt q r - zakZeroPt‖) =
      2 * C / c * (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ := by
    first
      | ring1
      | (field_simp; ring1)
      | field_simp
  have hg : gaussPhase d q r =
      ph (gaussZak ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ))) := rfl
  rw [hg]
  exact le_trans hstep (le_of_eq e)

/-- **L1.** `[HZ]`, `[HA]` and `[HV₂]` give `TransferHyp C₁ (698 K²)` (H14), with `K = 2 C / c` for
the constant `c` of `gaussZak_ge_linear` (H7). -/
theorem transferHyp_of_approx (hz : GaussZeroUnique) {C C₁ : ℝ} (HA : ZakApproxHyp C)
    (HV : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      |zakEnergy d (zakExt d (gaussPhase d)) - 2 * Real.pi * Real.log d| ≤ C₁) :
    ∃ K : ℝ, TransferHyp C₁ (698 * K ^ 2) := by
  obtain ⟨c, _, H⟩ := pointwisePhaseHyp_of_approx hz HA
  exact ⟨2 * C / c, transferHyp_of_pointwise HV H⟩

open Filter Topology in
/-- **L1, the reduced ledger without [HW].** Theorem 1.1 along odd `d` for the actual candidate
`f_d` (the conclusion of `main_odd_reduced` of H14 with `C = 698 K²`), from [HZ]
(`GaussZeroUnique`), [HA] (`ZakApproxHyp`), [HV₂] and [HLζ] (`ZakLowerBoundHyp`). -/
theorem main_odd_of_approx (hz : GaussZeroUnique) {CA C₁ : ℝ} (HA : ZakApproxHyp CA)
    (HV : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      |zakEnergy d (zakExt d (gaussPhase d)) - 2 * Real.pi * Real.log d| ≤ C₁)
    (HLζ : ZakLowerBoundHyp) :
    ∃ K : ℝ, ∃ C' : ℝ, ∃ D : ℕ,
      (∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
        Admissible (hermiteCand d) ∧
        |scaledEnergy (hermiteCand d) - 2 * π * Real.log d| ≤
          3 * C₁ + 4 * π + 32 * |698 * K ^ 2| ∧
        2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C' ≤ aMin d ∧
        aMin d ≤ 2 * π * Real.log d + C₁ ∧
        aMin d ≤ scaledEnergy (hermiteCand d) ∧
        scaledEnergy (hermiteCand d) - aMin d ≤
          7 * π * Real.log (Real.log d) + C' + (3 * C₁ + 4 * π + 32 * |698 * K ^ 2|)) ∧
      Tendsto (fun k : ℕ => aSeq (2 * k + 1) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop
        (𝓝 (2 * π)) ∧
      Tendsto (fun k : ℕ => ASeq hermiteFam (2 * k + 1) / aSeq (2 * k + 1)) atTop (𝓝 1) := by
  obtain ⟨K, HT⟩ := transferHyp_of_approx hz HA HV
  exact ⟨K, main_odd_reduced hz HA HT HLζ⟩

end BLT

end

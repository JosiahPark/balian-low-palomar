module

public import BLTAudit.DischargeHA
public import BLTAudit.DischargeHL

@[expose] public section

/-!
# N1. Theorem 1.1 along odd `d` with no named hypothesis

The conclusion of `main_odd_reduced` (H14) and of `milestone_odd` (H3), with every hypothesis
discharged: [HZ] by `gaussZeroUnique` (K3), [HV] by `gaussianTrialHyp_uncond` (J4, K4), [HA] by
`zak_approx` (L6), [HW] by `transferHyp_uncond` (L1, L7) and [HLζ] by `zakLowerBound` (M10).

For the finite-Hermite window `f_d = hermiteCand d` and all large odd `d`:
- `f_d` is admissible and `|d² E(f_d) − 2π log d| ≤ C`;
- `2π log d − 7π log log d − C' ≤ a_d ≤ 2π log d + C` and `a_d ≤ d² E(f_d)`;
- `d² E(f_d) − a_d ≤ 7π log log d + C' + C`;
- `a_d / log d → 2π` and `d² E(f_d) / a_d → 1` along odd `d`.

Only odd `d` is covered: the window `f_d` and the upper bound `a_d ≤ 2π log d + C` are proved along odd
`d` only. The lower bound holds for every large `d` (N2, `BLTAudit/DimensionCoverage.lean`).
-/

noncomputable section

open Filter Topology
open scoped Real

namespace BLT

/-- **N1. Theorem 1.1 along odd `d`**, with no named hypothesis: two-sided bounds for `a_d`, the
energy of the finite-Hermite window `f_d`, and the limits `a_d / log d → 2π` and
`d² E(f_d) / a_d → 1` along odd `d`. -/
theorem main_odd_uncond :
    ∃ C : ℝ, ∃ C' : ℝ, ∃ D : ℕ,
      (∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
        Admissible (hermiteCand d) ∧
        |scaledEnergy (hermiteCand d) - 2 * π * Real.log d| ≤ C ∧
        2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C' ≤ aMin d ∧
        aMin d ≤ 2 * π * Real.log d + C ∧
        aMin d ≤ scaledEnergy (hermiteCand d) ∧
        scaledEnergy (hermiteCand d) - aMin d ≤ 7 * π * Real.log (Real.log d) + C' + C) ∧
      Tendsto (fun k : ℕ => aSeq (2 * k + 1) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop
        (𝓝 (2 * π)) ∧
      Tendsto (fun k : ℕ => ASeq hermiteFam (2 * k + 1) / aSeq (2 * k + 1)) atTop (𝓝 1) := by
  obtain ⟨C₁, K, C', D, h, hlim, hratio⟩ := main_odd_of_zakLower zakLowerBound
  refine ⟨max C₁ (3 * C₁ + 4 * π + 32 * |698 * K ^ 2|), C', D, fun d _ hd hodd => ?_, hlim, hratio⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h d hd hodd
  have hm1 := le_max_left C₁ (3 * C₁ + 4 * π + 32 * |698 * K ^ 2|)
  have hm2 := le_max_right C₁ (3 * C₁ + 4 * π + 32 * |698 * K ^ 2|)
  exact ⟨h1, h2.trans hm2, h3, by linarith, h5, by linarith⟩

/-- **N1 (H3).** The milestone with no named hypothesis: `a_d / log d → 2π` along odd `d`. -/
theorem milestone_odd_uncond :
    Tendsto (fun k : ℕ => aSeq (2 * k + 1) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop
      (𝓝 (2 * π)) :=
  milestone_odd_of_zak zakLowerBound

/-- **N1 (H3).** The milestone bounds with no named hypothesis: for large odd `d`,
`2π log d − 7π log log d − C' ≤ a_d ≤ 2π log d + C`. -/
theorem milestone_odd_bounds_uncond :
    ∃ C : ℝ, ∃ C' : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C' ≤ aMin d ∧
        aMin d ≤ 2 * π * Real.log d + C := by
  obtain ⟨C, HG⟩ := gaussianTrialHyp_uncond
  obtain ⟨C', D, h⟩ := milestone_odd_bounds C HG lowerBound_uncond
  exact ⟨C, C', D, h⟩

end BLT

end

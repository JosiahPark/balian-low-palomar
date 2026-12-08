module

public import BLTAudit.Basic
public import BLTAudit.EvenUpperBound
public import BLTAudit.DimensionCoverage
public import BLTAudit.MainUnconditional
public import BLTAudit.MainConditional
public import BLTAudit.RelativeOptimality

@[expose] public section

/-!
# O4. Theorem 1.1 for every large `d`

Theorem 1.1 of the paper states that the minimal rescaled critical Gabor energy satisfies
`2π log d − 7π log log d − C ≤ a_d ≤ 2π log d + C`, so that `a_d / log d → 2π`, and that the
finite-Hermite window `f_d` attains `a_d` to relative order `O(log log d / log d)` along odd `d`.
Proved here, with no named hypothesis:

* `aMin_two_sided_uncond`: the two-sided bound for every large `d`, odd or even, from the lower bound
  `aMin_lower_uncond` (N2, Theorem 4.1) and the upper bound `aMin_le_uncond` (O3);
* `aSeq_div_log_tendsto`: the optimal discrete limit constant, `aSeq d / log d → 2π` over all `d`
  (`tendsto_div_log_of_bounds`, F2; `aSeq d = aMin d` for `d ≠ 0`);
* `main_uncond`: Theorem 1.1 as the paper states it: the two-sided bound for every large `d`, the limit
  over all `d`, and, along odd `d`, `f_d` admissible with `a_d ≤ d² E(f_d) ≤ a_d + 7π log log d + C`
  and `d² E(f_d) / a_d → 1` (from `main_odd_uncond`, N1).

The statements about `f_d` are along odd `d` only, as in the paper; for even `d` the upper bound comes
from the patched Gaussian window of O2, not from `f_d`.

What this file does NOT prove: anything about `f_d` for even `d`, which the paper does not claim.
-/

noncomputable section

open Filter Topology
open scoped Real

namespace BLT

/-- **O4.** The two-sided bound of Theorem 1.1 for every large `d`, odd or even. -/
theorem aMin_two_sided_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ aMin d ∧
        aMin d ≤ 2 * π * Real.log d + C := by
  obtain ⟨C₁, D₁, hlo⟩ := aMin_lower_uncond
  obtain ⟨C₂, D₂, hhi⟩ := aMin_le_uncond
  refine ⟨max C₁ C₂, max D₁ D₂, fun d _ hd => ⟨?_, ?_⟩⟩
  · have h := hlo d (le_trans (le_max_left _ _) hd)
    have hm := le_max_left C₁ C₂
    linarith
  · have h := hhi d (le_trans (le_max_right _ _) hd)
    have hm := le_max_right C₁ C₂
    linarith

/-- **O4.** The optimal discrete limit constant: `a_d / log d → 2π` over all `d`. -/
theorem aSeq_div_log_tendsto :
    Tendsto (fun d : ℕ => aSeq d / Real.log d) atTop (𝓝 (2 * π)) := by
  obtain ⟨C, D, h⟩ := aMin_two_sided_uncond
  refine tendsto_div_log_of_bounds aSeq C C ?_ ?_
  · filter_upwards [eventually_ge_atTop (max D 1)] with d hd
    have h1 : 1 ≤ d := le_trans (le_max_right D 1) hd
    haveI : NeZero d := ⟨by omega⟩
    rw [aSeq_eq d]
    exact (h d (le_trans (le_max_left _ _) hd)).1
  · filter_upwards [eventually_ge_atTop (max D 1)] with d hd
    have h1 : 1 ≤ d := le_trans (le_max_right D 1) hd
    haveI : NeZero d := ⟨by omega⟩
    rw [aSeq_eq d]
    exact (h d (le_trans (le_max_left _ _) hd)).2

/-- **O4.** Theorem 1.1 with no named hypothesis: the two-sided bound for every large `d`, the limit
`a_d / log d → 2π` over all `d`, and the relative optimality of `f_d` along odd `d`. -/
theorem main_uncond :
    ∃ C : ℝ, ∃ D : ℕ,
      (∀ (d : ℕ) [NeZero d], D ≤ d →
        2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ aMin d ∧
          aMin d ≤ 2 * π * Real.log d + C) ∧
      Tendsto (fun d : ℕ => aSeq d / Real.log d) atTop (𝓝 (2 * π)) ∧
      (∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
        Admissible (hermiteCand d) ∧
          aMin d ≤ scaledEnergy (hermiteCand d) ∧
          scaledEnergy (hermiteCand d) - aMin d ≤ 7 * π * Real.log (Real.log d) + C) ∧
      Tendsto (fun k : ℕ => ASeq hermiteFam (2 * k + 1) / aSeq (2 * k + 1)) atTop (𝓝 1) := by
  obtain ⟨C₀, D₀, h2⟩ := aMin_two_sided_uncond
  obtain ⟨C, C', D₁, hodd, _, hrel⟩ := main_odd_uncond
  refine ⟨max C₀ (C' + C), max D₀ D₁, fun d _ hd => ?_, aSeq_div_log_tendsto,
    fun d _ hd ho => ?_, hrel⟩
  · obtain ⟨hl, hu⟩ := h2 d (le_trans (le_max_left _ _) hd)
    have hm := le_max_left C₀ (C' + C)
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hadm, _, _, _, hle, hgap⟩ := hodd d (le_trans (le_max_right _ _) hd) ho
    have hm := le_max_right C₀ (C' + C)
    exact ⟨hadm, hle, by linarith⟩

end BLT

end

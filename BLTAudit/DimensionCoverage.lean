module

public import BLTAudit.DischargeHL
public import BLTAudit.MainUnconditional

@[expose] public section

/-!
# N2. Dimension coverage

The lower bound of Theorem 4.1 for the minimal energy holds for **every** large `d`, odd or even:
`2π log d − 7π log log d − C ≤ a_d` (`aMin_lower_uncond`, from `lowerBound_uncond`, M10 and H4).
Admissible windows exist for every `d` (`zakInv_admissible` with the constant array `1`), so `a_d`
is an infimum over a nonempty set and the bound is not vacuous.

The upper bound `a_d ≤ 2π log d + C`, the finite-Hermite window, and the limits `a_d / log d → 2π`
and `d² E(f_d) / a_d → 1` are proved along odd `d` only (N1, `main_odd_uncond`). The limit of
`a_d / log d` over all `d` is **not** claimed here: it would need an upper bound for even `d`, which
this project does not prove. What follows for all `d` is the one-sided statement
`liminf a_d / log d ≥ 2π`, in the form `2π − ε ≤ a_d / log d` for large `d` (`aMin_div_log_lower_uncond`).
-/

noncomputable section

open Filter Topology
open scoped Real

namespace BLT

/-- An admissible window exists for every `d`: `zakInv` of the constant unit array. -/
theorem exists_admissible (d : ℕ) [NeZero d] : ∃ f : ZMod (d * d) → ℂ, Admissible f :=
  ⟨_, zakInv_admissible (d := d) (fun _ _ => (1 : ℂ)) (fun _ _ => norm_one)⟩

/-- **N2.** The lower bound for every large `d` (odd or even), with no named hypothesis:
`2π log d − 7π log log d − C ≤ a_d`. The matching upper bound is proved along odd `d` only
(`main_odd_uncond`), so no limit over all `d` is claimed. -/
theorem aMin_lower_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ aMin d := by
  obtain ⟨CK, DL, hL⟩ := lowerBound_uncond.HL (2 * π + 1)
  obtain ⟨Dl, hl⟩ := exists_le_log (max 1 (-CK))
  refine ⟨CK, max DL Dl, fun d _ hd => ?_⟩
  have hDL : DL ≤ d := le_trans (le_max_left _ _) hd
  have hlg := hl d (le_trans (le_max_right _ _) hd)
  have h1 : 1 ≤ Real.log d := le_trans (le_max_left _ _) hlg
  have h2 : -CK ≤ Real.log d := le_trans (le_max_right _ _) hlg
  have hll : 0 ≤ 7 * π * Real.log (Real.log d) :=
    mul_nonneg (by positivity) (Real.log_nonneg h1)
  refine le_aMin_of_forall _ (exists_admissible d) fun f hf => ?_
  by_cases hE : scaledEnergy f ≤ (2 * π + 1) * Real.log d
  · exact hL d hDL f hf hE
  · push_neg at hE
    linarith

/-- **N2.** For every `ε > 0` and every large `d` (odd or even), `2π − ε ≤ a_d / log d`; that is,
`liminf a_d / log d ≥ 2π` over all `d`. -/
theorem aMin_div_log_lower_uncond (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → 2 * π - ε ≤ aMin d / Real.log d := by
  obtain ⟨C, D₀, h⟩ := aMin_lower_uncond
  -- `7π log log d + C ≤ ε log d` for large `d`
  have hlim : Tendsto (fun x : ℝ => (7 * π * Real.log x + C) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 := (h1.const_mul (7 * π)).add h2
    simp only [mul_zero, add_zero] at h3
    refine h3.congr fun x => ?_
    ring
  have hev : ∀ᶠ x : ℝ in atTop, (7 * π * Real.log x + C) / x < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨D₁, hD₁⟩ := exists_le_log (max a 1)
  refine ⟨max D₀ (max D₁ 3), fun d _ hd => ?_⟩
  have hd0 : D₀ ≤ d := le_trans (le_max_left _ _) hd
  have hlog : max a 1 ≤ Real.log d := hD₁ d (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd)
  have hL1 : 1 ≤ Real.log d := le_trans (le_max_right _ _) hlog
  have hLpos : 0 < Real.log d := lt_of_lt_of_le one_pos hL1
  obtain ⟨hlt, -⟩ := ha (Real.log d) (le_trans (le_max_left _ _) hlog)
  have hb : 7 * π * Real.log (Real.log d) + C < ε * Real.log d := by
    rwa [div_lt_iff₀ hLpos] at hlt
  have hlow := h d hd0
  rw [le_div_iff₀ hLpos]
  linarith
end BLT

end

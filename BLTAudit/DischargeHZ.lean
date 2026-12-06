module

public import BLTAudit.Basic
public import BLTAudit.GaussZeroUniqueProof
public import BLTAudit.MainOdd
public import BLTAudit.EnergyFromTransfer
public import BLTAudit.GaussVortexTwoSided
public import BLTAudit.PointwiseFromApprox
public import BLTAudit.LowerBoundZak

@[expose] public section

/-!
# K4. Discharging [HZ]

`gaussZeroUnique` (K3) proves `GaussZeroUnique` ([HZ]). This file restates the results of H2, H3,
H10, H14, J4 and L1 that took [HZ] as a hypothesis, with that hypothesis removed. Every proof is
the earlier theorem applied to `gaussZeroUnique`.

Proved here, with no named hypothesis:
* `gaussCand_admissible_odd`: for odd `d`, the Gaussian trial window is admissible (H2);
* `vortex2_uncond`: [HV₂], `|zakEnergy d (zakExt d (gaussPhase d)) − 2π log d| ≤ C₁` for large odd
  `d` (J4);
* `gaussianTrialHyp_uncond`: `GaussianTrialHyp C₁` of H3 holds for some `C₁`;
* `aMin_le_odd_uncond`: for large odd `d`, `aMin d ≤ 2π log d + C` (the Gaussian trial bound of
  H3 along odd `d`).

Proved here from the remaining named hypotheses only:
* `milestone_odd_of_lowerBound`, `milestone_odd_of_zak`: `aSeq (2k+1) / log (2k+1) → 2π` from [HL]
  (`LowerBoundHyp`) alone, or from [HLζ] (`ZakLowerBoundHyp`) alone (H3, H4);
* `nonvanish_of_approx_uncond` ([HN] from [HA], H10), `pointwisePhaseHyp_of_approx_uncond` ([HWpt]
  from [HA], L1), `transferHyp_of_pointwise_uncond` (`TransferHyp` from [HWpt], J4);
* `main_odd_reduced_uncond`: the conclusion of `main_odd_reduced` (H14) from [HA], [HW]
  (`TransferHyp`) and [HLζ];
* `main_odd_of_approx_uncond`: the conclusion of `main_odd_of_approx` (L1) from [HA]
  (`ZakApproxHyp`) and [HLζ] alone, [HV₂] now being `vortex2_uncond`.

NOT proved here: [HA] (section L), [HLζ] or [HL] (section M). So neither Theorem 1.1 nor
Theorem 4.1 is proved, and [HL] is still a hypothesis. The upper bound `aMin_le_odd_uncond` is only
for odd `d`; even `d` is not treated here.
-/

noncomputable section

open Filter Topology
open scoped Real

namespace BLT

/-- **K4 (H2).** For odd `d`, the Gaussian trial window is admissible. -/
theorem gaussCand_admissible_odd {d : ℕ} [NeZero d] (hodd : Odd d) : Admissible (gaussCand d) :=
  gaussCand_admissible gaussZeroUnique hodd

/-- **K4 (J4).** [HV₂] with no hypothesis. -/
theorem vortex2_uncond :
    ∃ C₁ : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      |zakEnergy d (zakExt d (gaussPhase d)) - 2 * Real.pi * Real.log d| ≤ C₁ :=
  vortex2_of_zeroUnique gaussZeroUnique

/-- **K4 (H3, J4).** The inputs `GaussianTrialHyp C₁` of H3 hold for some `C₁`. -/
theorem gaussianTrialHyp_uncond : ∃ C₁ : ℝ, GaussianTrialHyp C₁ :=
  gaussianTrialHyp_of_zeroUnique gaussZeroUnique

/-- **K4.** The Gaussian trial bound along odd `d`: `aMin d ≤ 2π log d + C` for large odd `d`. -/
theorem aMin_le_odd_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      aMin d ≤ 2 * π * Real.log d + C := by
  obtain ⟨C, HG⟩ := gaussianTrialHyp_uncond
  obtain ⟨D, hV⟩ := HG.vortex
  exact ⟨C, D, fun d _ hd hodd =>
    (aMin_le d _ (gaussCand_admissible_odd hodd)).trans (hV d hd hodd)⟩

/-- **K4 (H3).** The milestone along odd `d` from [HL] alone. -/
theorem milestone_odd_of_lowerBound (HL : LowerBoundHyp) :
    Tendsto (fun k : ℕ => aSeq (2 * k + 1) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop
      (𝓝 (2 * π)) := by
  obtain ⟨C, HG⟩ := gaussianTrialHyp_uncond
  exact milestone_odd C HG HL

/-- **K4 (H3, H4).** The milestone along odd `d` from [HLζ] alone. -/
theorem milestone_odd_of_zak (HLζ : ZakLowerBoundHyp) :
    Tendsto (fun k : ℕ => aSeq (2 * k + 1) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop
      (𝓝 (2 * π)) :=
  milestone_odd_of_lowerBound (lowerBound_of_zak HLζ)

/-- **K4 (H10).** [HN] from [HA] alone. -/
theorem nonvanish_of_approx_uncond {C : ℝ} (HA : ZakApproxHyp C) :
    ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d → ∀ q r : ZMod d, zak (groundC d) q r ≠ 0 :=
  nonvanish_of_approx gaussZeroUnique HA

/-- **K4 (L1).** [HWpt] from [HA] alone. -/
theorem pointwisePhaseHyp_of_approx_uncond {C : ℝ} (HA : ZakApproxHyp C) :
    ∃ c : ℝ, 0 < c ∧ PointwisePhaseHyp (2 * C / c) :=
  pointwisePhaseHyp_of_approx gaussZeroUnique HA

/-- **K4 (J4).** [HWpt] alone gives `TransferHyp C₁ (698 K²)` for some `C₁`. -/
theorem transferHyp_of_pointwise_uncond {K : ℝ} (H : PointwisePhaseHyp K) :
    ∃ C₁ : ℝ, TransferHyp C₁ (698 * K ^ 2) :=
  transferHyp_of_zeroUnique gaussZeroUnique H

/-- **K4 (H14).** The reduced ledger from [HA], [HW] (`TransferHyp`) and [HLζ]. -/
theorem main_odd_reduced_uncond {CA C₁ C : ℝ} (HA : ZakApproxHyp CA)
    (HT : TransferHyp C₁ C) (HLζ : ZakLowerBoundHyp) :
    ∃ C' : ℝ, ∃ D : ℕ,
      (∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
        Admissible (hermiteCand d) ∧
        |scaledEnergy (hermiteCand d) - 2 * π * Real.log d| ≤ 3 * C₁ + 4 * π + 32 * |C| ∧
        2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C' ≤ aMin d ∧
        aMin d ≤ 2 * π * Real.log d + C₁ ∧
        aMin d ≤ scaledEnergy (hermiteCand d) ∧
        scaledEnergy (hermiteCand d) - aMin d ≤
          7 * π * Real.log (Real.log d) + C' + (3 * C₁ + 4 * π + 32 * |C|)) ∧
      Tendsto (fun k : ℕ => aSeq (2 * k + 1) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop
        (𝓝 (2 * π)) ∧
      Tendsto (fun k : ℕ => ASeq hermiteFam (2 * k + 1) / aSeq (2 * k + 1)) atTop (𝓝 1) :=
  main_odd_reduced gaussZeroUnique HA HT HLζ

/-- **K4 (L1).** Theorem 1.1 along odd `d` for `f_d` from [HA] and [HLζ] alone: the conclusion of
`main_odd_of_approx` with [HZ] and [HV₂] discharged. Not a proof of Theorem 1.1. -/
theorem main_odd_of_approx_uncond {CA : ℝ} (HA : ZakApproxHyp CA) (HLζ : ZakLowerBoundHyp) :
    ∃ C₁ : ℝ, ∃ K : ℝ, ∃ C' : ℝ, ∃ D : ℕ,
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
  obtain ⟨C₁, hV⟩ := vortex2_uncond
  exact ⟨C₁, main_odd_of_approx gaussZeroUnique HA hV HLζ⟩

end BLT

end

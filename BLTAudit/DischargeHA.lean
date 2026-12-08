module

public import BLTAudit.ZakApproxProof
public import BLTAudit.DischargeHZ

@[expose] public section

/-!
# L7. Discharging the finite-Hermite hypotheses

`zak_approx` (L6d) proves [HA] (`ZakApproxHyp C` for some `C`), and K4 (`BLTAudit/DischargeHZ.lean`)
already removed [HZ] (K3, `gaussZeroUnique`) and [HV₂] (`vortex2_uncond`). So every input about the
finite-Hermite candidate `f_d` now holds with no named hypothesis. Each proof below is an earlier
conditional theorem applied to `zak_approx` (and, through K4, to `gaussZeroUnique`).

Proved here, with no named hypothesis:
* `nonvanish_uncond` ([HN], H10): for large odd `d`, `zak g_d` has no zero, so `f_d` is defined
  and admissible;
* `pointwisePhaseHyp_uncond` ([HWpt], L1): `PointwisePhaseHyp K` for some `K`;
* `phase_l2_uncond` ([HW], H17): for large odd `d` there is a unimodular `u₀` with
  `∑_{q,r} ‖ph (zak g_d q r) − u₀ · gaussPhase d q r‖² ≤ C log d / d²`;
* `transferHyp_uncond`: `TransferHyp C₁ C` (H14, [HV₂] and [HW]) for some `C₁`, `C`;
* `hermiteHyp_uncond`: `HermiteHyp C` (H3, [HN] and [HE]) for some `C`, in particular
  `|d² E(f_d) − 2π log d| ≤ C` for large odd `d`.

Proved here from the one remaining named hypothesis [HLζ] (`ZakLowerBoundHyp`, section M):
* `main_odd_of_zakLower`: the conclusion of `main_odd_of_approx_uncond` (K4) with [HA] discharged,
  i.e. Theorem 1.1 along odd `d` for the actual candidate `f_d`, assuming only [HLζ].

Not proved here: [HLζ] or [HL] (the vortex lower bound, section M), so neither Theorem 1.1 nor
Theorem 4.1 is proved; nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1 beyond the reduction to
[HLζ].
-/

noncomputable section

open Filter Topology
open scoped Real

namespace BLT

/-- **L7 ([HN]).** For large odd `d`, `zak g_d` has no zero, with no named hypothesis. -/
theorem nonvanish_uncond :
    ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d → ∀ q r : ZMod d, zak (groundC d) q r ≠ 0 := by
  obtain ⟨C, HA⟩ := zak_approx
  exact nonvanish_of_approx_uncond HA

/-- **L7 ([HWpt]).** The pointwise phase transfer `PointwisePhaseHyp K` holds for some `K`. -/
theorem pointwisePhaseHyp_uncond : ∃ K : ℝ, PointwisePhaseHyp K := by
  obtain ⟨C, HA⟩ := zak_approx
  obtain ⟨c, -, hK⟩ := pointwisePhaseHyp_of_approx_uncond HA
  exact ⟨2 * C / c, hK⟩

/-- **L7 ([HW]).** For large odd `d` there is a unimodular `u₀` with
`∑_{q,r} ‖ph (zak g_d q r) − u₀ · gaussPhase d q r‖² ≤ C log d / d²`, with no named hypothesis. -/
theorem phase_l2_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d → ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      ∑ q : ZMod d, ∑ r : ZMod d, ‖ph (zak (groundC d) q r) - u₀ * gaussPhase d q r‖ ^ 2 ≤
        C * Real.log d / (d : ℝ) ^ 2 := by
  obtain ⟨K, hK⟩ := pointwisePhaseHyp_uncond
  exact ⟨698 * K ^ 2, phase_l2_of_pointwise hK⟩

/-- **L7.** `TransferHyp C₁ C` (H14: [HV₂] and [HW]) holds for some `C₁`, `C`. -/
theorem transferHyp_uncond : ∃ C₁ C : ℝ, TransferHyp C₁ C := by
  obtain ⟨K, hK⟩ := pointwisePhaseHyp_uncond
  obtain ⟨C₁, hT⟩ := transferHyp_of_pointwise_uncond hK
  exact ⟨C₁, 698 * K ^ 2, hT⟩

/-- **L7 (`HermiteHyp`).** The inputs of H3 about the finite-Hermite candidate, [HN] and [HE]
(`|d² E(f_d) − 2π log d| ≤ C` for large odd `d`), hold for some `C`, with no named hypothesis. -/
theorem hermiteHyp_uncond : ∃ C : ℝ, HermiteHyp C := by
  obtain ⟨CA, HA⟩ := zak_approx
  obtain ⟨C₁, C, hT⟩ := transferHyp_uncond
  exact ⟨3 * C₁ + 4 * π + 32 * |C|, hermiteHyp_of_transfer gaussZeroUnique HA hT⟩

/-- **L7.** Theorem 1.1 along odd `d` for the actual candidate `f_d`, from [HLζ]
(`ZakLowerBoundHyp`) alone: the conclusion of `main_odd_of_approx_uncond` with [HA] discharged by
`zak_approx`. Not a proof of Theorem 1.1: [HLζ] is still a hypothesis. -/
theorem main_odd_of_zakLower (HLζ : ZakLowerBoundHyp) :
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
  obtain ⟨CA, HA⟩ := zak_approx
  exact main_odd_of_approx_uncond HA HLζ

end BLT

module

public import BLTAudit.Defs
public import BLTAudit.ZakCriterionConverse
public import BLTAudit.ZakInverse
public import BLTAudit.ZakEnergyIdentity
public import BLTAudit.TotalCharge
public import BLTAudit.GroundState
public import BLTAudit.ZakTheta
public import BLTAudit.ZakGluing
public import BLTAudit.ZakZero
public import BLTAudit.ZakConformal
public import BLTAudit.ZakDerivNonzero
public import BLTAudit.GaussZeroUniqueProof
public import BLTAudit.DischargeHZ
public import BLTAudit.GaussVortexZak
public import BLTAudit.DischargeHL
public import BLTAudit.DimensionCoverage
public import BLTAudit.EvenUpperBound
public import BLTAudit.MainUnconditional
public import BLTAudit.MainAllD

/-!
# Proved results selected for Palomar

This module re-exports the 26 library declarations selected by `comparator.json`. Their
proofs are in `BLTAudit/` and its Mathlib dependency closure. It does not import `Challenge`.

The check below fails the build if any selected result transitively uses `sorryAx`,
`Lean.ofReduceBool`, or any axiom beyond the three standard permitted axioms. Comparator
additionally checks these proofs against the independent `Challenge`.
-/

open Lean Elab Command in
run_cmd
  for n in [``BLT.zakIndex_bijective,
      ``BLT.ip_gabor_orthonormal_iff_zak_norm,
      ``BLT.zak_zakInv,
      ``BLT.zakInv_admissible,
      ``BLT.zak_energy_identity_of_isTwisted,
      ``BLT.total_charge_one,
      ``BLT.ground_state,
      ``BLT.summable_gaussZak_term,
      ``BLT.gaussZak_add_one_left,
      ``BLT.gaussZak_add_one_right,
      ``BLT.gaussZak_half_half,
      ``BLT.deriv_gaussZak_snd_zero,
      ``BLT.deriv_gaussZak_fst_zero_ne_zero,
      ``BLT.gaussZeroUnique,
      ``BLT.gaussCand_admissible_odd,
      ``BLT.gaussCand_scaledEnergy_eq,
      ``BLT.vortex2_uncond,
      ``BLT.aMin_le_odd_uncond,
      ``BLT.zakLowerBound,
      ``BLT.lowerBound_uncond,
      ``BLT.aMin_lower_uncond,
      ``BLT.aMin_le_uncond,
      ``BLT.main_odd_uncond,
      ``BLT.aMin_two_sided_uncond,
      ``BLT.aSeq_div_log_tendsto,
      ``BLT.main_uncond] do
    for a in (← collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Palomar result {n} depends on the forbidden axiom {a}"

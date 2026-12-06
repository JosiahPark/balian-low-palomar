module

public import BLTAudit.VortexDyadicSum
public import BLTAudit.EnergyFromTransfer
public import BLTAudit.DefectCount

@[expose] public section

/-!
# H17. [HW] from a pointwise phase bound with the `1/r` profile (§3.3, (U12)–(U13))

Paper §3.3: the phase error of the finite-Hermite window is `O(h)` on the nearest sites and
decays like `h² / r` away from the zero, and "its summed norm is what makes (U14) work":
`‖W − U‖²_{ℓ²} ≤ C h² ∑ h²/r² = O(h² log (1/h))` (U13). With `h = 1/d`, `gridPt q r` and
`z₀ = zakZeroPt` of H16a, proved here:

* `norm_gridPt_sub_lt_one`: every grid point lies within `1` of `z₀`;
* `one_div_two_mul_le_norm_gridPt`: for odd `d`, `1/(2d) ≤ ‖gridPt q r − z₀‖` (H9);
* `inv_sq_gridPt_le_four`: hence `h² / ‖gridPt q r − z₀‖² ≤ 4` for odd `d`;
* `sum_gridPt_inv_sq_le`: **the dyadic count**: for odd `d`,
  `∑_{q,r} h² / ‖gridPt q r − z₀‖² ≤ 324 + 25 log₂ d` (at most `81` sites within `4h`, each at
  most `4`, by `card_gridPt_core_le` of H16a; the rest in `log₂ d` dyadic shells, each at most
  `25`, by `sum_gridPt_annulus_inv_sq_le` of H16b);
* `natLog_mul_log_two_le`: `(log₂ d) · log 2 ≤ log d`, and `sum_gridPt_inv_sq_le_log`: for odd
  `d ≥ 2` the count is at most `698 log d`;
* `PointwisePhaseHyp K` (**[HWpt]**, a definition of this file, used only as a hypothesis): for
  large odd `d` there is a unimodular `u₀` with
  `‖ph (zak g_d q r) − u₀ · gaussPhase d q r‖ ≤ K h² / ‖gridPt q r − z₀‖` for all `q r`;
* `phase_l2_of_pointwise` (item H17): `[HWpt] → [HW]`, with the constant `698 K²`: the field
  `phase_l2` of `TransferHyp` (H14);
* `transferHyp_of_pointwise`: `[HV₂]` and `[HWpt]` give `TransferHyp C₁ (698 K²)`, so
  `main_odd_reduced` of H14 applies with [HWpt] in place of [HW].

Neither [HA] nor [HZ] is used here: the lower bound `‖gridPt − z₀‖ ≥ 1/(2d)` holds on the odd
grid outright.

What this file does NOT prove: [HWpt] itself (the pointwise transfer (U12), which needs the
uniform Zak approximation [HA] and the local expansion of `F` at its zero), [HV₂], [HW] without
[HWpt], (U4), (U14), [HU], Theorem 4.1 or Theorem 1.1. H3 and H14 keep [HV₂] and [HLζ] as named
hypotheses, and this file adds [HWpt].
-/

noncomputable section

namespace BLT

variable {d : ℕ} [NeZero d]

/-- Every grid point lies within `1` of `z₀`. -/
theorem norm_gridPt_sub_lt_one (q r : ZMod d) : ‖gridPt q r - zakZeroPt‖ < 1 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsq : ‖gridPt q r - zakZeroPt‖ ^ 2 =
      ((r.val : ℝ) / (d : ℝ) - 1 / 2) ^ 2 + (((-q).val : ℝ) / (d : ℝ) - 1 / 2) ^ 2 :=
    norm_sub_zakZeroPt_sq ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ))
  have hx0 : 0 ≤ (r.val : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) hd.le
  have hy0 : 0 ≤ ((-q).val : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) hd.le
  have hx1 : (r.val : ℝ) / (d : ℝ) < 1 := val_div_lt_one r
  have hy1 : ((-q).val : ℝ) / (d : ℝ) < 1 := val_div_lt_one (-q)
  have hlt : ‖gridPt q r - zakZeroPt‖ ^ 2 < 1 := by
    rw [hsq]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1.le), mul_nonneg hy0 (sub_nonneg.mpr hy1.le)]
  nlinarith [norm_nonneg (gridPt q r - zakZeroPt)]

/-- On the odd grid, `1/(2d) ≤ ‖gridPt q r − z₀‖` (H9). -/
theorem one_div_two_mul_le_norm_gridPt (hodd : Odd d) (q r : ZMod d) :
    1 / (2 * (d : ℝ)) ≤ ‖gridPt q r - zakZeroPt‖ :=
  odd_grid_norm_sub_zakZeroPt hodd q r

/-- On the odd grid, `h² / ‖gridPt q r − z₀‖² ≤ 4`. -/
theorem inv_sq_gridPt_le_four (hodd : Odd d) (q r : ZMod d) :
    (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2 ≤ 4 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd0 : (d : ℝ) ≠ 0 := hd.ne'
  have h0 : (0 : ℝ) < 1 / (2 * (d : ℝ)) := one_div_pos.mpr (mul_pos two_pos hd)
  have h1 : (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2 ≤
      (1 / (d : ℝ)) ^ 2 / (1 / (2 * (d : ℝ))) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos h0 2)
      (pow_le_pow_left₀ h0.le (one_div_two_mul_le_norm_gridPt hodd q r) 2)
  have e : (1 / (d : ℝ)) ^ 2 / (1 / (2 * (d : ℝ))) ^ 2 = 4 := by
    first
      | (field_simp; ring)
      | field_simp
      | (rw [div_pow, div_pow, one_pow, one_pow, one_div_div, mul_pow]; field_simp)
  linarith

/-- **The dyadic count.** On the odd grid, `∑ h² / ‖gridPt − z₀‖² ≤ 324 + 25 log₂ d`. -/
theorem sum_gridPt_inv_sq_le (hodd : Odd d) :
    ∑ p : ZMod d × ZMod d, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2 ≤
      324 + 25 * (Nat.log 2 d : ℝ) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : ZMod d × ZMod d => 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2)
  have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hltR : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by exact_mod_cast hlt
  rw [pow_succ] at hltR
  have hpos : (0 : ℝ) < 2 ^ (Nat.log 2 d) := by positivity
  have hK : (1 : ℝ) ≤ 2 ^ (Nat.log 2 d) * (4 / (d : ℝ)) := by
    have e : 2 ^ (Nat.log 2 d) * (4 / (d : ℝ)) = 4 * 2 ^ (Nat.log 2 d) / (d : ℝ) := by ring
    rw [e, le_div_iff₀ hd]
    linarith
  have hA := sum_gridPt_annulus_inv_sq_le (Nat.log 2 d)
    (Finset.univ.filter fun p : ZMod d × ZMod d => 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2,
      lt_of_lt_of_le (norm_gridPt_sub_lt_one p.1 p.2) hK⟩)
  have hcard := card_gridPt_core_le
    (Finset.univ.filter fun p : ZMod d × ZMod d => ¬ (4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖))
    (fun p hp => le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2))
  have hcore := Finset.sum_le_card_nsmul
    (Finset.univ.filter fun p : ZMod d × ZMod d => ¬ (4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖))
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2) 4
    (fun p _ => inv_sq_gridPt_le_four hodd p.1 p.2)
  rw [nsmul_eq_mul] at hcore
  have hsum := add_le_add hA hcore
  linarith [hsplit, hsum, hcard]

/-- `(log₂ d) · log 2 ≤ log d`. -/
theorem natLog_mul_log_two_le {n : ℕ} (hn : n ≠ 0) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
  have hR : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn
  have hpos : (0 : ℝ) < 2 ^ (Nat.log 2 n) := by positivity
  have h := Real.log_le_log hpos hR
  rwa [Real.log_pow] at h

/-- The dyadic count in the form of [HW]: on the odd grid with `d ≥ 2`,
`∑ h² / ‖gridPt − z₀‖² ≤ 698 log d`. -/
theorem sum_gridPt_inv_sq_le_log (hodd : Odd d) (hd2 : 2 ≤ d) :
    ∑ p : ZMod d × ZMod d, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2 ≤
      698 * Real.log d := by
  have h1 := sum_gridPt_inv_sq_le hodd
  have h2 := natLog_mul_log_two_le (NeZero.ne d)
  have hl2 := half_le_log_two
  have hld : 1 / 2 ≤ Real.log d := half_le_log_of_two_le (by exact_mod_cast hd2)
  have hK0 : (0 : ℝ) ≤ (Nat.log 2 d : ℝ) := Nat.cast_nonneg _
  have hK : (Nat.log 2 d : ℝ) ≤ 2 * Real.log d := by
    nlinarith [mul_nonneg hK0 (sub_nonneg.mpr hl2)]
  linarith

/-- **[HWpt]**: for large odd `d` there is a unimodular `u₀` with
`‖ph (zak g_d q r) − u₀ · gaussPhase d q r‖ ≤ K h² / ‖gridPt q r − z₀‖`, the pointwise transfer
(U12) with the `1/r` profile. Not proved in this project. -/
def PointwisePhaseHyp (K : ℝ) : Prop :=
  ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d → ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧ ∀ q r : ZMod d,
    ‖ph (zak (groundC d) q r) - u₀ * gaussPhase d q r‖ ≤
      K * (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖

/-- **H17.** `[HWpt] → [HW]`, with the constant `698 K²`. -/
theorem phase_l2_of_pointwise {K : ℝ} (H : PointwisePhaseHyp K) :
    ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d → ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      ∑ q : ZMod d, ∑ r : ZMod d, ‖ph (zak (groundC d) q r) - u₀ * gaussPhase d q r‖ ^ 2 ≤
        698 * K ^ 2 * Real.log d / (d : ℝ) ^ 2 := by
  obtain ⟨D, hD⟩ := H
  refine ⟨max D 2, ?_⟩
  intro d _ hd hodd
  obtain ⟨u₀, hu₀, hpt⟩ := hD d (le_trans (le_max_left _ _) hd) hodd
  refine ⟨u₀, hu₀, ?_⟩
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
  have hterm : ∀ q r : ZMod d, ‖ph (zak (groundC d) q r) - u₀ * gaussPhase d q r‖ ^ 2 ≤
      K ^ 2 * (1 / (d : ℝ)) ^ 2 * ((1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2) := by
    intro q r
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpt q r) 2
    have e : (K * (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖) ^ 2 =
        K ^ 2 * (1 / (d : ℝ)) ^ 2 * ((1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2) := by
      ring
    rw [e] at h
    exact h
  have hsum : (∑ q : ZMod d, ∑ r : ZMod d, (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2) ≤
      698 * Real.log d :=
    (Fintype.sum_prod_type'
      (fun q r : ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2)).symm.le.trans
      (sum_gridPt_inv_sq_le_log hodd hd2)
  calc ∑ q : ZMod d, ∑ r : ZMod d, ‖ph (zak (groundC d) q r) - u₀ * gaussPhase d q r‖ ^ 2
      ≤ ∑ q : ZMod d, ∑ r : ZMod d,
          K ^ 2 * (1 / (d : ℝ)) ^ 2 * ((1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => hterm q r
    _ = K ^ 2 * (1 / (d : ℝ)) ^ 2 *
          ∑ q : ZMod d, ∑ r : ZMod d, (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2 := by
        first
          | simp only [Finset.mul_sum]
          | (rw [Finset.mul_sum]; congr 1; funext q; rw [Finset.mul_sum])
    _ ≤ K ^ 2 * (1 / (d : ℝ)) ^ 2 * (698 * Real.log d) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 698 * K ^ 2 * Real.log d / (d : ℝ) ^ 2 := by
        first
          | ring
          | (field_simp; ring)
          | field_simp

/-- `[HV₂]` and `[HWpt]` give `TransferHyp C₁ (698 K²)`, the input of `main_odd_reduced` (H14). -/
theorem transferHyp_of_pointwise {C₁ K : ℝ}
    (HV : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      |zakEnergy d (zakExt d (gaussPhase d)) - 2 * Real.pi * Real.log d| ≤ C₁)
    (H : PointwisePhaseHyp K) : TransferHyp C₁ (698 * K ^ 2) :=
  ⟨HV, phase_l2_of_pointwise H⟩

end BLT

end

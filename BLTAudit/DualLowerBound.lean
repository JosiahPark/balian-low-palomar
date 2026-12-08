module

public import BLTAudit.GrowthDirichlet
public import BLTAudit.DiscreteDuality
public import BLTAudit.InitialRadii

@[expose] public section

/-!
# M9. (L17) by duality

For a twisted unit array `ζ`, with `η = 1 / log d`, `B` the bad plaquettes (M1), `S₀ = 10 #B`,
`R_d = d / √(log d)` and `T_d = R_d / S₀`: if `log d > 16` and `S₀ ≤ R_d`, then
`2π log T_d ≤ (1 + (4π + 1) / log d) A_d`, the hypothesis of `lower_bound_arithmetic` (E5).

Proof: the ball growth (M4) gives the test function `ψ = growthPsi` (M6) with plaquette averages `Ψ`;
its edge differences vanish on the large edges (both plaquettes of a large edge are bad and their centres
are at torus distance `≤ 1`); discrete duality (M8) gives
`A_d ≥ (1 − η²/12) (2 ∑_p Ψ_p (2π n_p − 2π/d²) − ∑ X²)`; then `∑ Ψ_p n_p = L`, `|∑ Ψ_p| ≤ π R_d² L` (M6),
`∑ X² ≤ 2π L` (M7) and `L ≥ log T_d ≥ 0` (M6) give `A_d ≥ 2π L (1 − η²/12)(1 − 2π / log d)`.

Not proved here: the choice of `d` large enough and the final arithmetic (M10, E5); nothing toward
[HU], [HL], Theorem 4.1 or Theorem 1.1 beyond (L17).
-/

noncomputable section

open Finset
open scoped Real

namespace BLT

/-- Iterated periodicity in the first index. -/
theorem dualLB_periodic_mul_q {d : ℕ} {F : ℤ → ℤ → ℝ} (hq : ∀ q r, F (q + d) r = F q r) (k q r : ℤ) :
    F (q + d * k) r = F q r := by
  induction k using Int.induction_on generalizing q with
  | zero => simp
  | succ n ih =>
    have e : q + (d : ℤ) * ((n : ℤ) + 1) = (q + d * n) + d := by ring
    rw [e, hq, ih]
  | pred n ih =>
    have e : q + (d : ℤ) * (-(n : ℤ) - 1) + d = q + d * (-n) := by ring
    have h1 := hq (q + (d : ℤ) * (-(n : ℤ) - 1)) r
    rw [e, ih] at h1
    exact h1.symm

/-- Iterated periodicity in the second index. -/
theorem dualLB_periodic_mul_r {d : ℕ} {F : ℤ → ℤ → ℝ} (hr : ∀ q r, F q (r + d) = F q r) (k q r : ℤ) :
    F q (r + d * k) = F q r := by
  induction k using Int.induction_on generalizing r with
  | zero => simp
  | succ n ih =>
    have e : r + (d : ℤ) * ((n : ℤ) + 1) = (r + d * n) + d := by ring
    rw [e, hr, ih]
  | pred n ih =>
    have e : r + (d : ℤ) * (-(n : ℤ) - 1) + d = r + d * (-n) := by ring
    have h1 := hr q (r + (d : ℤ) * (-(n : ℤ) - 1))
    rw [e, ih] at h1
    exact h1.symm

/-- A doubly periodic function is determined by the reduced indices. -/
theorem dualLB_periodic_emod {d : ℕ} {F : ℤ → ℤ → ℝ} (hq : ∀ q r, F (q + d) r = F q r)
    (hr : ∀ q r, F q (r + d) = F q r) (q r : ℤ) : F q r = F (q % d) (r % d) := by
  have e1 : q = q % d + d * (q / d) := (Int.emod_add_mul_ediv q d).symm
  have e2 : r = r % d + d * (r / d) := (Int.emod_add_mul_ediv r d).symm
  calc F q r = F (q % d + d * (q / d)) (r % d + d * (r / d)) := by rw [← e1, ← e2]
    _ = F (q % d) (r % d + d * (r / d)) := dualLB_periodic_mul_q hq _ _ _
    _ = F (q % d) (r % d) := dualLB_periodic_mul_r hr _ _ _

/-- Iterated periodicity of badness. -/
theorem dualLB_isBad_emod {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) (η : ℝ) (q r : ℤ) :
    IsBadPlaq d ζ η q r ↔ IsBadPlaq d ζ η (q % d) (r % d) := by
  classical
  let F : ℤ → ℤ → ℝ := fun q r => if IsBadPlaq d ζ η q r then 1 else 0
  have hq : ∀ q r, F (q + d) r = F q r := by
    intro q r
    simp only [F, isBadPlaq_add_period_q h hd η q r]
  have hr : ∀ q r, F q (r + d) = F q r := by
    intro q r
    simp only [F, isBadPlaq_add_period_r h hd η q r]
  have e := dualLB_periodic_emod hq hr q r
  simp only [F] at e
  by_cases h1 : IsBadPlaq d ζ η q r
  · rw [if_pos h1] at e
    by_cases h2 : IsBadPlaq d ζ η (q % d) (r % d)
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [if_neg h2] at e
      norm_num at e
  · rw [if_neg h1] at e
    by_cases h2 : IsBadPlaq d ζ η (q % d) (r % d)
    · rw [if_pos h2] at e
      norm_num at e
    · exact ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩

/-- The reduced index pair of an integer plaquette. -/
def dualLB_red (d : ℕ) (q r : ℤ) : ℕ × ℕ := ((q % d).toNat, (r % d).toNat)

theorem dualLB_red_cast {d : ℕ} (hd : 0 < d) (q : ℤ) : (((q % d).toNat : ℕ) : ℤ) = q % d :=
  Int.toNat_of_nonneg (Int.emod_nonneg q (by exact_mod_cast hd.ne'))

theorem dualLB_red_lt {d : ℕ} (hd : 0 < d) (q : ℤ) : (q % d).toNat < d := by
  have h1 : q % d < d := Int.emod_lt_of_pos q (by exact_mod_cast hd)
  have h0 : 0 ≤ q % d := Int.emod_nonneg q (by exact_mod_cast hd.ne')
  omega

/-- A bad integer plaquette reduces to a member of `badPlaquettes`. -/
theorem dualLB_red_mem {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) {η : ℝ} {q r : ℤ}
    (hb : IsBadPlaq d ζ η q r) : dualLB_red d q r ∈ badPlaquettes d ζ η := by
  rw [mem_badPlaquettes_iff]
  refine ⟨dualLB_red_lt hd q, dualLB_red_lt hd r, ?_⟩
  show IsBadPlaq d ζ η (((q % d).toNat : ℕ) : ℤ) (((r % d).toNat : ℕ) : ℤ)
  rw [dualLB_red_cast hd, dualLB_red_cast hd]
  exact (dualLB_isBad_emod h hd η q r).mp hb

/-- Torus distance is invariant under lattice translates of the second argument. -/
theorem dualLB_torusDist_add_latticePt_right {d : ℝ} (hd : 0 < d) (z w : ℂ) (m₁ m₂ : ℤ) :
    torusDist d z (w + latticePt d m₁ m₂) = torusDist d z w := by
  rw [torusDist_comm hd, torusDist_add_latticePt_left hd, torusDist_comm hd]

/-- Reduced centres of the two plaquettes of a `q`-edge are at torus distance `≤ 1`. -/
theorem dualLB_dist_red_r {d : ℕ} (hd : 0 < d) (q r : ℤ) :
    torusDist d (plaqCenter (dualLB_red d q r)) (plaqCenter (dualLB_red d q (r - 1))) ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨m₁, m₂, e1⟩ := plaqCenter_emod hd q r
  obtain ⟨n₁, n₂, e2⟩ := plaqCenter_emod hd q (r - 1)
  unfold dualLB_red
  rw [e1, e2, torusDist_add_latticePt_left hdR, dualLB_torusDist_add_latticePt_right hdR]
  exact torusDist_plaqCenterZ_sub_r hdR q r

/-- Reduced centres of the two plaquettes of an `r`-edge are at torus distance `≤ 1`. -/
theorem dualLB_dist_red_q {d : ℕ} (hd : 0 < d) (q r : ℤ) :
    torusDist d (plaqCenter (dualLB_red d q r)) (plaqCenter (dualLB_red d (q - 1) r)) ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨m₁, m₂, e1⟩ := plaqCenter_emod hd q r
  obtain ⟨n₁, n₂, e2⟩ := plaqCenter_emod hd (q - 1) r
  unfold dualLB_red
  rw [e1, e2, torusDist_add_latticePt_left hdR, dualLB_torusDist_add_latticePt_right hdR]
  exact torusDist_plaqCenterZ_sub_q hdR q r

/-- The arithmetic factor: `(1 + (4π+1)/ℓ) (1 − (1/ℓ)²/12)(1 − 2π/ℓ) ≥ 1` for `ℓ > 16`. -/
theorem dualLB_factor {ℓ : ℝ} (hℓ : 16 < ℓ) :
    1 ≤ (1 + (4 * π + 1) / ℓ) * ((1 - (1 / ℓ) ^ 2 / 12) * (1 - 2 * π / ℓ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  set u : ℝ := 1 / ℓ with hu
  have hu0 : 0 < u := by rw [hu]; exact one_div_pos.mpr hℓ0
  have hu1 : u ≤ 1 / 16 := by
    rw [hu, div_le_div_iff₀ hℓ0 (by norm_num)]
    linarith
  have e1 : (4 * π + 1) / ℓ = (4 * π + 1) * u := by rw [hu]; ring
  have e2 : 2 * π / ℓ = 2 * π * u := by rw [hu]; ring
  rw [e1, e2]
  have hπ3 : 3 < π := Real.pi_gt_three
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  have hπsq : π ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
  have hA : 0 ≤ (2 * π + 1) - 2 * π * (4 * π + 1) * u - u / 12 * (1 + (2 * π + 1) * u) := by
    have h1 : 2 * π * (4 * π + 1) * u ≤ 2 * π * (4 * π + 1) / 16 := by
      have h0 : 0 ≤ 2 * π * (4 * π + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hu1 h0
      linarith
    have h2 : u / 12 * (1 + (2 * π + 1) * u) ≤ 1 / 16 / 12 * (1 + (2 * π + 1) / 16) := by
      have h3 : (2 * π + 1) * u ≤ (2 * π + 1) / 16 := by nlinarith
      have h4 : 0 ≤ 1 + (2 * π + 1) * u := add_nonneg zero_le_one (mul_nonneg (by positivity) hu0.le)
      calc u / 12 * (1 + (2 * π + 1) * u) ≤ 1 / 16 / 12 * (1 + (2 * π + 1) * u) := by
            apply mul_le_mul_of_nonneg_right _ h4; linarith
        _ ≤ 1 / 16 / 12 * (1 + (2 * π + 1) / 16) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    nlinarith [hπsq, hπ3, h1, h2]
  have hexp : (1 + (4 * π + 1) * u) * ((1 - u ^ 2 / 12) * (1 - 2 * π * u)) - 1 =
      u * ((2 * π + 1) - 2 * π * (4 * π + 1) * u - u / 12 * (1 + (2 * π + 1) * u)) +
        u ^ 3 / 12 * (2 * π * (4 * π + 1) * u) := by ring
  have hB : 0 ≤ u ^ 3 / 12 * (2 * π * (4 * π + 1) * u) :=
    mul_nonneg (div_nonneg (pow_nonneg hu0.le 3) (by norm_num)) (mul_nonneg (by positivity) hu0.le)
  have hC := mul_nonneg hu0.le hA
  linarith

/-- **M9, (L17) by duality.** If `log d > 16` and `S₀ = 10 #bad ≤ R_d = d/√(log d)`, then
`2π log (R_d / S₀) ≤ (1 + (4π + 1)/log d) A_d`. -/
theorem two_pi_log_T_le_dual {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hlog : 16 < Real.log d)
    (hS : 10 * ((badPlaquettes d ζ (1 / Real.log d)).card : ℝ) ≤ (d : ℝ) / Real.sqrt (Real.log d)) :
    2 * π * Real.log ((d : ℝ) / Real.sqrt (Real.log d) / (10 * (badPlaquettes d ζ (1 / Real.log d)).card)) ≤
      (1 + (4 * π + 1) / Real.log d) * zakEnergy d ζ := by
  classical
  -- basic sizes
  have hℓ0 : 0 < Real.log d := by linarith
  have hd1 : (1 : ℝ) < d := by
    by_contra hc
    push_neg at hc
    have : Real.log d ≤ 0 := Real.log_nonpos (Nat.cast_nonneg d) hc
    linarith
  have hd : 0 < d := by exact_mod_cast (lt_trans zero_lt_one hd1)
  have hdR : (0 : ℝ) < d := by linarith
  set ℓ := Real.log d with hℓ
  set η : ℝ := 1 / ℓ with hη
  set B := badPlaquettes d ζ η with hBdef
  set R : ℝ := (d : ℝ) / Real.sqrt ℓ with hRdef
  have hη0 : 0 ≤ η := by rw [hη]; exact (one_div_pos.mpr hℓ0).le
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hℓ0]; linarith
  have hsq : 4 < Real.sqrt ℓ := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hsq0 : 0 < Real.sqrt ℓ := by linarith
  have hR4 : 4 * R < d := by
    rw [hRdef, mul_div_assoc', div_lt_iff₀ hsq0]
    have := mul_lt_mul_of_pos_left hsq hdR
    linarith
  have hR0 : 0 < R := by rw [hRdef]; exact div_pos hdR hsq0
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hd17 : (17 : ℝ) < d := by
    have : ℓ ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos hdR
    linarith
  have hηsmall : 4 * η + 2 * π / (d : ℝ) ^ 2 < 2 * π := by
    have h1 : η ≤ 1 / 16 := by
      rw [hη, div_le_div_iff₀ hℓ0 (by norm_num)]; linarith
    have h5 : (2 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have h7 : 2 * π / (d : ℝ) ^ 2 ≤ 2 * π / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h5
    linarith [Real.pi_gt_three]
  have hBne : B.Nonempty := badPlaquettes_nonempty h hd hηsmall
  have hBcard : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBne.card_pos
  have hS' : 10 * (B.card : ℝ) ≤ R := hS
  -- the ball growth and the test function
  obtain ⟨E⟩ := exists_growthEpochs (d := (d : ℝ)) B hBne hS' hR4
  set T : ℝ := R / (10 * B.card) with hTdef
  have hT1 : 1 ≤ T := by
    rw [hTdef, le_div_iff₀ (by linarith : (0 : ℝ) < 10 * B.card)]; linarith
  set Ψ : ℤ → ℤ → ℝ := fun q r => plaqAvg (growthPsi E ζ) q r with hΨ
  have hΨq : ∀ q r, Ψ (q + d) r = Ψ q r := fun q r =>
    plaqAvg_growthPsi_add_period_q hd hR4 E q r
  have hΨr : ∀ q r, Ψ q (r + d) = Ψ q r := fun q r =>
    plaqAvg_growthPsi_add_period_r hd hR4 E q r
  -- Ψ at a bad integer plaquette is Ψ at its reduction
  have hΨred : ∀ q r : ℤ, Ψ q r = plaqAvg (growthPsi E ζ) ((dualLB_red d q r).1 : ℤ) ((dualLB_red d q r).2 : ℤ) := by
    intro q r
    rw [dualLB_periodic_emod hΨq hΨr q r]
    simp only [dualLB_red, dualLB_red_cast hd, hΨ]
  -- the dual field vanishes on the large edges
  have hXQ : ∀ q r : ℤ, η ≤ |aQ d ζ q r| → Ψ q r - Ψ q (r - 1) = 0 := by
    intro q r hq
    obtain ⟨hb1, hb2⟩ := isBadPlaq_of_large_aQ hq
    have hm1 := dualLB_red_mem h hd hb1
    have hm2 := dualLB_red_mem h hd hb2
    have hclose : torusDist d (plaqCenter (dualLB_red d q r)) (plaqCenter (dualLB_red d q (r - 1))) < 20 :=
      lt_of_le_of_lt (dualLB_dist_red_r hd q r) (by norm_num)
    have := plaqAvg_growthPsi_eq_of_close (ζ := ζ) hd hR4 E hm1 hm2 hclose
    rw [hΨred q r, hΨred q (r - 1), this, sub_self]
  have hXR : ∀ q r : ℤ, η ≤ |aR ζ q r| → Ψ (q - 1) r - Ψ q r = 0 := by
    intro q r hq
    obtain ⟨hb1, hb2⟩ := isBadPlaq_of_large_aR hq
    have hm1 := dualLB_red_mem h hd hb1
    have hm2 := dualLB_red_mem h hd hb2
    have hclose : torusDist d (plaqCenter (dualLB_red d q r)) (plaqCenter (dualLB_red d (q - 1) r)) < 20 :=
      lt_of_le_of_lt (dualLB_dist_red_q hd q r) (by norm_num)
    have := plaqAvg_growthPsi_eq_of_close (ζ := ζ) hd hR4 E hm1 hm2 hclose
    rw [hΨred q r, hΨred (q - 1) r, this, sub_self]
  -- duality (M8)
  have hdual := zakEnergy_ge_dual h.norm_eq_one hη0 hη1 (fun q r => Ψ q r - Ψ q (r - 1))
    (fun q r => Ψ (q - 1) r - Ψ q r) hXQ hXR
  have hstokes := sum_edge_mul_dual_eq h hd Ψ hΨq hΨr
  -- the sums of M6 and M7
  set L := growthL E ζ with hL
  have hBsub : B ⊆ range d ×ˢ range d := by
    intro p hp
    rw [hBdef, mem_badPlaquettes_iff] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1, Finset.mem_range.mpr hp.2.1⟩
  have hoff : ∀ q < d, ∀ r < d, (q, r) ∉ B → plaquetteCharge d ζ q r = 0 := by
    intro q hq r hr hnot
    apply plaquetteCharge_eq_zero_of_not_bad h.norm_eq_one hηsmall
    intro hb
    apply hnot
    rw [hBdef, mem_badPlaquettes_iff]
    exact ⟨hq, hr, hb⟩
  have hpair : ∑ q ∈ range d, ∑ r ∈ range d, Ψ q r * (plaquetteCharge d ζ q r : ℝ) = L :=
    sum_plaqAvg_mul_charge hd hR4 E hBsub hoff
  have habs : |∑ q ∈ range d, ∑ r ∈ range d, Ψ q r| ≤ π * R ^ 2 * L := abs_sum_plaqAvg_le hd hR4 E
  have hdir : ∑ q ∈ range d, ∑ r ∈ range d,
      ((Ψ q r - Ψ q ((r : ℤ) - 1)) ^ 2 + (Ψ ((q : ℤ) - 1) r - Ψ q r) ^ 2) ≤ 2 * π * L :=
    sum_sq_plaqAvg_diff_le hd hR4 E
  have htot : ∑ p ∈ B, (plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) : ℝ) = 1 := by
    have h1 := total_charge_one h hd
    have h2 : ∑ p ∈ range d ×ˢ range d, (plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) : ℝ) = 1 := by
      rw [Finset.sum_product]
      exact_mod_cast h1
    rw [← h2]
    refine Finset.sum_subset hBsub ?_
    intro p hp hpB
    have hp' := Finset.mem_product.mp hp
    rw [hoff p.1 (Finset.mem_range.mp hp'.1) p.2 (Finset.mem_range.mp hp'.2) hpB]
    simp
  have hLT : Real.log T ≤ L := log_le_growthL hd hR4 E htot
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL0 : 0 ≤ L := le_trans hlogT0 hLT
  -- assemble the inequality
  set Sa := ∑ q ∈ range d, ∑ r ∈ range d,
      (aQ d ζ q r * (Ψ q r - Ψ q ((r : ℤ) - 1)) + aR ζ q r * (Ψ ((q : ℤ) - 1) r - Ψ q r)) with hSa
  set Sx := ∑ q ∈ range d, ∑ r ∈ range d,
      ((Ψ q r - Ψ q ((r : ℤ) - 1)) ^ 2 + (Ψ ((q : ℤ) - 1) r - Ψ q r) ^ 2) with hSx
  have hsplit : ∑ q ∈ range d, ∑ r ∈ range d,
      (2 * (aQ d ζ q r * (Ψ q r - Ψ q ((r : ℤ) - 1)) + aR ζ q r * (Ψ ((q : ℤ) - 1) r - Ψ q r)) -
        (Ψ q r - Ψ q ((r : ℤ) - 1)) ^ 2 - (Ψ ((q : ℤ) - 1) r - Ψ q r) ^ 2) = 2 * Sa - Sx := by
    rw [hSa, hSx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  have hdual' : (1 - η ^ 2 / 12) * (2 * Sa - Sx) ≤ zakEnergy d ζ := by
    rw [← hsplit]
    exact hdual
  have hSa_eq : Sa = 2 * π * L - 2 * π / (d : ℝ) ^ 2 * ∑ q ∈ range d, ∑ r ∈ range d, Ψ q r := by
    -- `set Sa` has already folded the left side of `hstokes` into `Sa`
    have hst : Sa = ∑ q ∈ range d, ∑ r ∈ range d,
        Ψ q r * (2 * π * (plaquetteCharge d ζ q r : ℝ) - 2 * π / (d : ℝ) ^ 2) := hstokes
    rw [hst, ← hpair, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  have hR2 : R ^ 2 = (d : ℝ) ^ 2 / ℓ := by
    rw [hRdef, div_pow, Real.sq_sqrt hℓ0.le]
  have hgauge : 2 * π / (d : ℝ) ^ 2 * |∑ q ∈ range d, ∑ r ∈ range d, Ψ q r| ≤ 2 * π * (π / ℓ) * L := by
    have h1 : 2 * π / (d : ℝ) ^ 2 * |∑ q ∈ range d, ∑ r ∈ range d, Ψ q r| ≤
        2 * π / (d : ℝ) ^ 2 * (π * R ^ 2 * L) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have h2 : 2 * π / (d : ℝ) ^ 2 * (π * R ^ 2 * L) = 2 * π * (π / ℓ) * L := by
      have hd0' : (d : ℝ) ≠ 0 := hdR.ne'
      have hℓ' : ℓ ≠ 0 := hℓ0.ne'
      rw [hR2]
      field_simp
    linarith
  have hSa_ge : 2 * π * L - 2 * π * (π / ℓ) * L ≤ Sa := by
    rw [hSa_eq]
    have := neg_abs_le (∑ q ∈ range d, ∑ r ∈ range d, Ψ q r)
    have h3 : 2 * π / (d : ℝ) ^ 2 * (∑ q ∈ range d, ∑ r ∈ range d, Ψ q r) ≤
        2 * π / (d : ℝ) ^ 2 * |∑ q ∈ range d, ∑ r ∈ range d, Ψ q r| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    linarith
  have hfac0 : 0 ≤ 1 - η ^ 2 / 12 := by nlinarith [mul_le_mul hη1 hη1 hη0 zero_le_one]
  have hmain : (1 - η ^ 2 / 12) * ((1 - 2 * π / ℓ) * (2 * π * L)) ≤ zakEnergy d ζ := by
    have h1 : (1 - 2 * π / ℓ) * (2 * π * L) ≤ 2 * Sa - Sx := by
      have e : (1 - 2 * π / ℓ) * (2 * π * L) = 2 * (2 * π * L - 2 * π * (π / ℓ) * L) - 2 * π * L := by
        ring
      rw [e]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 hfac0) hdual'
  -- final arithmetic
  have hfactor := dualLB_factor hlog
  have hη' : η = 1 / ℓ := hη
  rw [hη'] at hmain
  have hc0 : 0 ≤ 1 + (4 * π + 1) / ℓ := add_nonneg zero_le_one (div_nonneg (by positivity) hℓ0.le)
  have hTL : 2 * π * Real.log T ≤ 2 * π * L :=
    mul_le_mul_of_nonneg_left hLT (by positivity)
  have hstep : 2 * π * L ≤ (1 + (4 * π + 1) / ℓ) *
      ((1 - (1 / ℓ) ^ 2 / 12) * ((1 - 2 * π / ℓ) * (2 * π * L))) := by
    have e : (1 + (4 * π + 1) / ℓ) * ((1 - (1 / ℓ) ^ 2 / 12) * ((1 - 2 * π / ℓ) * (2 * π * L))) =
        ((1 + (4 * π + 1) / ℓ) * ((1 - (1 / ℓ) ^ 2 / 12) * (1 - 2 * π / ℓ))) * (2 * π * L) := by ring
    rw [e]
    have h2 : 0 ≤ 2 * π * L := mul_nonneg (by positivity) hL0
    have h3 := mul_le_mul_of_nonneg_right hfactor h2
    linarith
  have hfin := mul_le_mul_of_nonneg_left hmain hc0
  show 2 * π * Real.log T ≤ (1 + (4 * π + 1) / ℓ) * zakEnergy d ζ
  linarith

end BLT

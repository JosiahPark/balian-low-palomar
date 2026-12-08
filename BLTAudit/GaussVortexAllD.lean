module

public import BLTAudit.Basic
public import BLTAudit.PhasePerturbation
public import BLTAudit.SitePerturbation
public import BLTAudit.GaussPhasePatched
public import BLTAudit.EvenUpperBound

@[expose] public section

/-!
# O5. Proposition 3.1 for every large `d`, with the zero of the Gaussian array patched

Proposition 3.1 of the paper is (U4), `E_h(U) = 2π log(1/h) + O(1)` for the Gaussian phase array `U`
on the odd grid; in Lean it is `vortex2_uncond` (K4). For even `d` the grid meets the zero of the
Gaussian Zak transform and `U` vanishes at one site. With that entry replaced by `1` (`gaussPhaseP d`,
O2), this file proves the same two-sided bound for every large `d`, odd or even, with no named
hypothesis:

* `siteTerms_le_eight_of_norm_le`: for an array of modulus at most `1`, each site costs at most `8`
  (`sq_norm_sub_le_four` of I1, `norm_mag` of B1);
* `sum_siteTerms_le_of_diff_le`: the perturbation step of O1 for a new array of modulus at most `1`;
* `diffSites_comm`, `norm_gaussPhase_le_one` (`norm_ph_le_one` of H11);
* `zakEnergy_gaussPhaseP_ge`: `2π log d − C ≤ zakEnergy d (zakExt d (gaussPhaseP d))` for every large
  `d`: the annulus sum of `gaussPhase d` (`gauss_annulus_sum`, I3, which holds for every `d`), moved to
  the patched array at a cost of at most `24`, is at most the whole energy (`sum_siteTerms_le_zakEnergy`,
  J3);
* `zakEnergy_gaussPhaseP_two_sided`: with the upper half `zakEnergy_gaussPhaseP_le` (O3),
  `|zakEnergy d (zakExt d (gaussPhaseP d)) − 2π log d| ≤ C` for every large `d`;
* `gaussCandP_energy_two_sided`: the same for the rescaled energy of the window `gaussCandP d`.

For odd `d` the patch changes nothing (`gaussPhaseP_eq_of_odd`, O2), so this contains (U4) as the
paper states it. The paper states (U4) for odd `d` only; the even case here is an addition.

What this file does NOT prove: anything about the finite-Hermite window `f_d` for even `d`.
-/

noncomputable section

open scoped Real

namespace BLT

variable {d : ℕ} [NeZero d]

/-- For an array of modulus at most `1`, each site costs at most `8`. -/
theorem siteTerms_le_eight_of_norm_le (v : ZMod d → ZMod d → ℂ) (hv : ∀ q r, ‖v q r‖ ≤ 1)
    (p : ZMod d × ZMod d) : siteTerms d (zakExt d v) p ≤ 8 := by
  have hζ : ∀ x : ℤ × ℤ, ‖zakExt d v x‖ ≤ 1 := by
    intro x
    unfold zakExt
    rw [norm_mul, norm_twistFactor, one_mul]
    exact hv _ _
  have hm : ‖mag d (p.2.val : ℤ) * zakExt d v ((p.1.val : ℤ) + 1, (p.2.val : ℤ))‖ ≤ 1 := by
    rw [norm_mul, norm_mag, one_mul]
    exact hζ _
  have h1 := sq_norm_sub_le_four _ _ (hζ ((p.1.val : ℤ), (p.2.val : ℤ) + 1))
    (hζ ((p.1.val : ℤ), (p.2.val : ℤ)))
  have h2 := sq_norm_sub_le_four _ _ hm (hζ ((p.1.val : ℤ), (p.2.val : ℤ)))
  unfold siteTerms
  linarith

/-- **O5.** The perturbation step of O1 for a new array of modulus at most `1`. -/
theorem sum_siteTerms_le_of_diff_le (u v : ZMod d → ZMod d → ℂ) (hv : ∀ q r, ‖v q r‖ ≤ 1)
    (S : Finset (ZMod d × ZMod d)) :
    ∑ p ∈ S, siteTerms d (zakExt d v) p ≤
      ∑ p ∈ S, siteTerms d (zakExt d u) p + 24 * ((diffSites u v).card : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p ∈ touchedSites u v)
    (siteTerms d (zakExt d v))
  have hin : ∑ p ∈ S.filter (fun p => p ∈ touchedSites u v), siteTerms d (zakExt d v) p ≤
      ∑ p ∈ S.filter (fun p => p ∈ touchedSites u v), (8 : ℝ) :=
    Finset.sum_le_sum fun p _ => siteTerms_le_eight_of_norm_le v hv p
  have h8 : ∑ p ∈ S.filter (fun p => p ∈ touchedSites u v), (8 : ℝ) =
      ((S.filter (fun p => p ∈ touchedSites u v)).card : ℝ) * 8 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : S.filter (fun p => p ∈ touchedSites u v) ⊆ touchedSites u v := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hcard : ((S.filter (fun p => p ∈ touchedSites u v)).card : ℝ) ≤
      ((touchedSites u v).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hout : ∑ p ∈ S.filter (fun p => ¬ p ∈ touchedSites u v), siteTerms d (zakExt d v) p =
      ∑ p ∈ S.filter (fun p => ¬ p ∈ touchedSites u v), siteTerms d (zakExt d u) p :=
    Finset.sum_congr rfl fun p hp => siteTerms_eq_of_not_mem (Finset.mem_filter.mp hp).2
  have hle : ∑ p ∈ S.filter (fun p => ¬ p ∈ touchedSites u v), siteTerms d (zakExt d u) p ≤
      ∑ p ∈ S, siteTerms d (zakExt d u) p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => siteTerms_nonneg d (zakExt d u) p
  have h3 : ((touchedSites u v).card : ℝ) ≤ 3 * ((diffSites u v).card : ℝ) := by
    exact_mod_cast card_touchedSites_le u v
  linarith

/-- The sites where two arrays differ do not depend on the order of the arrays. -/
theorem diffSites_comm (u v : ZMod d → ZMod d → ℂ) : diffSites u v = diffSites v u := by
  ext p
  rw [mem_diffSites, mem_diffSites]
  exact ne_comm

/-- The Gaussian phase array has modulus at most `1` (it is `0` at a zero of `F`). -/
theorem norm_gaussPhase_le_one (q r : ZMod d) : ‖gaussPhase d q r‖ ≤ 1 := by
  unfold gaussPhase
  exact norm_ph_le_one _

/-- **O5.** The lower half: `2π log d − C ≤ zakEnergy d (zakExt d (gaussPhaseP d))` for every large
`d`, odd or even. -/
theorem zakEnergy_gaussPhaseP_ge :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      2 * Real.pi * Real.log d - C ≤ zakEnergy d (zakExt d (gaussPhaseP d)) := by
  obtain ⟨R₀, hR₀, CA, hA⟩ := gauss_annulus_sum
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / R₀)
  refine ⟨2 * Real.pi * |Real.log (R₀ / 4)| + |CA| + 24, N, ?_⟩
  intro d _ hd
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hNd : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hceil : 6 / R₀ ≤ (d : ℝ) := (hN.trans_le hNd).le
  have h6 : 6 / (d : ℝ) ≤ R₀ := by
    rw [div_le_iff₀ hdpos]
    have h' : 6 ≤ (d : ℝ) * R₀ := (div_le_iff₀ hR₀).mp hceil
    linarith [mul_comm R₀ (d : ℝ)]
  have hA' : |∑ p ∈ annulusSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p -
      2 * Real.pi * Real.log (R₀ * (d : ℝ) / 4)| ≤ CA := hA d R₀ h6 le_rfl
  have hG : ∀ q r : ZMod d, ‖gaussPhase d q r‖ ≤ 1 := fun q r => norm_gaussPhase_le_one q r
  have pA := sum_siteTerms_le_of_diff_le (gaussPhaseP d) (gaussPhase d) hG (annulusSites d R₀)
  have hc1 : ((diffSites (gaussPhaseP d) (gaussPhase d)).card : ℝ) ≤ 1 := by
    rw [diffSites_comm]
    exact_mod_cast (card_diffSites_gauss_le_one (d := d))
  have hlow := sum_siteTerms_le_zakEnergy (d := d) (zakExt d (gaussPhaseP d)) (annulusSites d R₀)
  have hlog : Real.log (R₀ * (d : ℝ) / 4) = Real.log d + Real.log (R₀ / 4) := by
    rw [show R₀ * (d : ℝ) / 4 = (d : ℝ) * (R₀ / 4) by ring]
    exact Real.log_mul hdpos.ne' (div_pos hR₀ (by norm_num : (0 : ℝ) < 4)).ne'
  have hA1 := (abs_le.mp hA').1
  rw [hlog] at hA1
  have hsplit : 2 * Real.pi * (Real.log d + Real.log (R₀ / 4)) =
      2 * Real.pi * Real.log d + 2 * Real.pi * Real.log (R₀ / 4) := by ring
  have h2π : 0 ≤ 2 * Real.pi := by positivity
  have hL2 : 2 * Real.pi * (-|Real.log (R₀ / 4)|) ≤ 2 * Real.pi * Real.log (R₀ / 4) :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) h2π
  have hneg : 2 * Real.pi * (-|Real.log (R₀ / 4)|) = -(2 * Real.pi * |Real.log (R₀ / 4)|) := by
    ring
  have hCA := le_abs_self CA
  linarith

/-- **O5.** Proposition 3.1 for every large `d`, odd or even: with the zero of the Gaussian phase
array patched, `|zakEnergy d (zakExt d (gaussPhaseP d)) − 2π log d| ≤ C`. -/
theorem zakEnergy_gaussPhaseP_two_sided :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      |zakEnergy d (zakExt d (gaussPhaseP d)) - 2 * Real.pi * Real.log d| ≤ C := by
  obtain ⟨C₁, D₁, hhi⟩ := zakEnergy_gaussPhaseP_le
  obtain ⟨C₂, D₂, hlo⟩ := zakEnergy_gaussPhaseP_ge
  refine ⟨max C₁ C₂, max D₁ D₂, fun d _ hd => ?_⟩
  have h1 := hhi d (le_trans (le_max_left _ _) hd)
  have h2 := hlo d (le_trans (le_max_right _ _) hd)
  have m1 := le_max_left C₁ C₂
  have m2 := le_max_right C₁ C₂
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- **O5.** The patched Gaussian trial window has `|d² E − 2π log d| ≤ C` for every large `d`. -/
theorem gaussCandP_energy_two_sided :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      |scaledEnergy (gaussCandP d) - 2 * π * Real.log d| ≤ C := by
  obtain ⟨C, D, h⟩ := zakEnergy_gaussPhaseP_two_sided
  refine ⟨C, D, fun d _ hd => ?_⟩
  rw [gaussCandP_scaledEnergy_eq]
  exact h d hd

end BLT

end

module

public import BLTAudit.Basic
public import BLTAudit.SitePerturbation
public import BLTAudit.GaussPhasePatched
public import BLTAudit.GaussVortexTwoSided
public import BLTAudit.GaussOuterSum
public import BLTAudit.DischargeHZ

@[expose] public section

/-!
# O3. The upper bound `a_d ≤ 2π log d + C` for every large `d`, odd or even

Notation as in sections I, J and O of the roadmap: `siteTerms d ζ p` (J3) are the two edge terms of
`zakEnergy d ζ` at the site `p`; `gaussPhaseP d` is the Gaussian phase array with its zero replaced by
`1`, and `gaussCandP d = Z⁻¹ (d⁻¹ gaussPhaseP d)` (O2). Proved here, with no named hypothesis:

* `zakEnergy_gaussPhaseP_le`: there are `C` and `D` with
  `zakEnergy d (zakExt d (gaussPhaseP d)) ≤ 2π log d + C` for every `d ≥ D`;
* `aMin_le_uncond`: `aMin d ≤ 2π log d + C` for every large `d` (the window `gaussCandP d`, admissible
  by O2);
* `aMin_le_even_uncond`: the same statement for even `d` only, as roadmap item O3 states it.

The proof is J4's (`zakEnergy_gauss_two_sided_of_parts`), with the array changed. `zakEnergy_le_cover`
(J3) splits the energy of the patched array into six partial sums. The core and the corner are bounded
by `648` and `8` (`core_sites_sum_le` of I1, `sum_cornerSites_siteTerms_le` of J3), which need only the
unit modulus of the patched array. The annulus, outer and seam sums of `gaussPhase d` are bounded by
`gauss_annulus_sum` (I3), `gauss_outer_sum_le` (I4), `gauss_qseam_sum_le` (J1) and `gauss_rseam_sum_le`
(J2), which hold for every `d`; `sum_siteTerms_le_of_diff` (O1) with `card_diffSites_gauss_le_one`
(O2) moves each of them to the patched array at a cost of at most `24`. With `R = R₀` of I3 and
`D > 6 / R₀`, the constant is `C = 2π |log (R₀ / 4)| + |C_A| + |C_O| + |C_Q| + |C_R| + 752`
(`752 = 648 + 8 + 4 · 24`), not explicit since the constants of I3, I4, J1 and J2 are not.

For odd `d` the patched window is the Gaussian trial window (`gaussPhaseP_eq_of_odd`, O2), so this
also re-proves `aMin_le_odd_uncond` (K4).

What this file does NOT prove: a lower bound for the patched array, any statement about the
finite-Hermite window `f_d` for even `d` (the paper claims `f_d` only along odd `d`), or the lower
bound of Theorem 4.1 (section M); O4 combines this upper bound with N2.
-/

noncomputable section

open scoped Real

namespace BLT

/-- **O3.** The Zak energy of the patched Gaussian phase array is at most `2π log d + C` for every
large `d`, odd or even. -/
theorem zakEnergy_gaussPhaseP_le :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      zakEnergy d (zakExt d (gaussPhaseP d)) ≤ 2 * Real.pi * Real.log d + C := by
  obtain ⟨R₀, hR₀, CA, hA⟩ := gauss_annulus_sum
  obtain ⟨CO, hO⟩ := gauss_outer_sum_le gaussZeroUnique hR₀
  obtain ⟨CQ, hQ⟩ := gauss_qseam_sum_le gaussZeroUnique hR₀
  obtain ⟨CR, hRs⟩ := gauss_rseam_sum_le gaussZeroUnique hR₀
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / R₀)
  refine ⟨2 * Real.pi * |Real.log (R₀ / 4)| + |CA| + |CO| + |CQ| + |CR| + 752, N, ?_⟩
  intro d _ hd
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hNd : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hceil : 6 / R₀ ≤ (d : ℝ) := (hN.trans_le hNd).le
  have h6 : 6 / (d : ℝ) ≤ R₀ := by
    rw [div_le_iff₀ hdpos]
    have h' : 6 ≤ (d : ℝ) * R₀ := (div_le_iff₀ hR₀).mp hceil
    linarith [mul_comm R₀ (d : ℝ)]
  -- the four partial sums of the Gaussian phase array (every `d`)
  have hA' : |∑ p ∈ annulusSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p -
      2 * Real.pi * Real.log (R₀ * (d : ℝ) / 4)| ≤ CA := hA d R₀ h6 le_rfl
  have hO' : ∑ p ∈ outerSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p ≤ CO := hO d
  have hQ' : ∑ p ∈ qSeamSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p ≤ CQ :=
    hQ d (qSeamSites d R₀) fun p hp => mem_qSeamSites.mp hp
  have hR' : ∑ p ∈ rSeamSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p ≤ CR :=
    hRs d (rSeamSites d R₀) fun p hp => mem_rSeamSites.mp hp
  -- the patched array: unit modulus, and at most one changed site
  have hv : ∀ q r : ZMod d, ‖gaussPhaseP d q r‖ = 1 := fun q r => norm_gaussPhaseP q r
  have hζ : ∀ p : ℤ × ℤ, ‖zakExt d (gaussPhaseP d) p‖ = 1 := norm_zakExt (gaussPhaseP d) hv
  have hc1 : ((diffSites (gaussPhase d) (gaussPhaseP d)).card : ℝ) ≤ 1 := by
    exact_mod_cast (card_diffSites_gauss_le_one (d := d))
  have pA := sum_siteTerms_le_of_diff (gaussPhase d) (gaussPhaseP d) hv (annulusSites d R₀)
  have pO := sum_siteTerms_le_of_diff (gaussPhase d) (gaussPhaseP d) hv (outerSites d R₀)
  have pQ := sum_siteTerms_le_of_diff (gaussPhase d) (gaussPhaseP d) hv (qSeamSites d R₀)
  have pR := sum_siteTerms_le_of_diff (gaussPhase d) (gaussPhaseP d) hv (rSeamSites d R₀)
  -- the cover, the core and the corner for the patched array
  have hup := zakEnergy_le_cover (d := d) (zakExt d (gaussPhaseP d)) R₀
  have hc : ∑ p ∈ coreSites d, siteTerms d (zakExt d (gaussPhaseP d)) p ≤ 648 :=
    core_sites_sum_le (d := d) (zakExt d (gaussPhaseP d)) hζ
  have hk := sum_cornerSites_siteTerms_le (d := d) (zakExt d (gaussPhaseP d)) hζ
  -- `log (R₀ d / 4) = log d + log (R₀ / 4)`
  have hlog : Real.log (R₀ * (d : ℝ) / 4) = Real.log d + Real.log (R₀ / 4) := by
    rw [show R₀ * (d : ℝ) / 4 = (d : ℝ) * (R₀ / 4) by ring]
    exact Real.log_mul hdpos.ne' (div_pos hR₀ (by norm_num : (0 : ℝ) < 4)).ne'
  have hA2 := (abs_le.mp hA').2
  rw [hlog] at hA2
  have hsplit : 2 * Real.pi * (Real.log d + Real.log (R₀ / 4)) =
      2 * Real.pi * Real.log d + 2 * Real.pi * Real.log (R₀ / 4) := by ring
  have h2π : 0 ≤ 2 * Real.pi := by positivity
  have hL1 : 2 * Real.pi * Real.log (R₀ / 4) ≤ 2 * Real.pi * |Real.log (R₀ / 4)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) h2π
  have hCA := le_abs_self CA
  have hCO := le_abs_self CO
  have hCQ := le_abs_self CQ
  have hCR := le_abs_self CR
  linarith

/-- **O3.** `aMin d ≤ 2π log d + C` for every large `d`, odd or even. -/
theorem aMin_le_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → aMin d ≤ 2 * π * Real.log d + C := by
  obtain ⟨C, D, h⟩ := zakEnergy_gaussPhaseP_le
  refine ⟨C, D, fun d _ hd => ?_⟩
  have h1 := aMin_le d (gaussCandP d) gaussCandP_admissible
  rw [gaussCandP_scaledEnergy_eq] at h1
  exact h1.trans (h d hd)

/-- **O3.** The upper bound for even `d`: `aMin d ≤ 2π log d + C` for every large even `d`. -/
theorem aMin_le_even_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Even d →
      aMin d ≤ 2 * π * Real.log d + C := by
  obtain ⟨C, D, h⟩ := aMin_le_uncond
  exact ⟨C, D, fun d _ hd _ => h d hd⟩

end BLT

end

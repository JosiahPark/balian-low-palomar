module

public import BLTAudit.Basic
public import BLTAudit.ZakEnergySites
public import BLTAudit.GaussAnnulusSum
public import BLTAudit.GaussSeamQ
public import BLTAudit.GaussSeamR
public import BLTAudit.PhaseL2FromPointwise

@[expose] public section

/-!
# J4. [HV₂] from [HZ]: the assembly of (U4) for the Gaussian phase array

Notation as in sections I and J of the roadmap: `h = 1/d`, `z₀ = zakZeroPt`,
`ρ p = ‖gridPt p.1 p.2 − z₀‖`, and `siteTerms d ζ p` (J3) the two edge terms of `zakEnergy d ζ` at
the site `p`. This file proves, with **[HZ]** (`GaussZeroUnique`, H2) as a named hypothesis only:

* `norm_zakExt_gaussPhase`: for odd `d`, `zakExt d (gaussPhase d)` has modulus `1` everywhere
  (`gaussZak_grid_ne_zero` of H2, `norm_ph` of H1, `norm_zakExt` of H4);
* `zakEnergy_gauss_two_sided_of_parts`: for one odd `d` and one radius `R`, bounds on the annulus,
  outer, `q`-seam and `r`-seam partial sums give
  `2π log (R d / 4) − C_A ≤ zakEnergy d (zakExt d (gaussPhase d)) ≤ 2π log (R d / 4) + C_A + 656 + C_O + C_Q + C_R`
  (the lower bound from the annulus sites alone, `sum_siteTerms_le_zakEnergy` of J3; the upper bound
  from `zakEnergy_le_cover` of J3, `core_sites_sum_le` of I1 (`≤ 648`) and
  `sum_cornerSites_siteTerms_le` of J3 (`≤ 8`));
* `vortex2_of_zeroUnique`: **[HV₂] from [HZ]**: there are `C₁` and `D` with
  `|zakEnergy d (zakExt d (gaussPhase d)) − 2π log d| ≤ C₁` for every odd `d ≥ D`, the field
  `vortex2` of `TransferHyp` (H14). Here `R = R₀` of `gauss_annulus_sum` (I3), `D > 6 / R₀`, the outer
  sites by `gauss_outer_sum_le` (I4), the seams by `gauss_qseam_sum_le` (J1) and
  `gauss_rseam_sum_le` (J2), and `log (R₀ d / 4) = log d + log (R₀ / 4)`;
* `transferHyp_of_zeroUnique`: [HZ] and [HWpt] (`PointwisePhaseHyp K`, H17) give
  `TransferHyp C₁ (698 K²)` for some `C₁` (`transferHyp_of_pointwise` of H17);
* `gaussianTrialHyp_of_zeroUnique`: [HZ] alone gives `GaussianTrialHyp C₁` (H3) for some `C₁`,
  that is, [HV] (the one-sided (3.3) for the Gaussian trial window) follows from [HZ].

The constant `C₁ = 2π |log (R₀ / 4)| + |C_A| + 656 + |C_O| + |C_Q| + |C_R|` is not explicit, since
`R₀`, `C_A` (I3) and `C_O`, `C_Q`, `C_R` (I4, J1, J2) are not. Oddness of `d` is used only for the
unit modulus of the array (through [HZ]).

What this file does NOT prove: [HZ] itself (items K2, K3), [HW] or [HWpt], [HA], [HLζ] or [HL];
so neither [HU] unconditionally nor Theorem 4.1 nor Theorem 1.1 of the paper. Every statement here
assumes `GaussZeroUnique`.
-/

noncomputable section

namespace BLT

variable {d : ℕ} [NeZero d]

/-- For odd `d`, under [HZ], the continued Gaussian phase array is unimodular. -/
theorem norm_zakExt_gaussPhase (hz : GaussZeroUnique) (hodd : Odd d) (p : ℤ × ℤ) :
    ‖zakExt d (gaussPhase d) p‖ = 1 :=
  norm_zakExt (gaussPhase d) (fun q r => norm_ph (gaussZak_grid_ne_zero hz hodd q r)) p

/-- **J4, one `d`.** The two-sided bound from the partial sums over the annulus, the outer sites
and the two seams (the core and the corner are bounded here). -/
theorem zakEnergy_gauss_two_sided_of_parts (hz : GaussZeroUnique) (hodd : Odd d)
    {R CA CO CQ CR : ℝ}
    (hA : |∑ p ∈ annulusSites d R, siteTerms d (zakExt d (gaussPhase d)) p -
      2 * Real.pi * Real.log (R * (d : ℝ) / 4)| ≤ CA)
    (hO : ∑ p ∈ outerSites d R, siteTerms d (zakExt d (gaussPhase d)) p ≤ CO)
    (hQ : ∑ p ∈ qSeamSites d R, siteTerms d (zakExt d (gaussPhase d)) p ≤ CQ)
    (hR : ∑ p ∈ rSeamSites d R, siteTerms d (zakExt d (gaussPhase d)) p ≤ CR) :
    2 * Real.pi * Real.log (R * (d : ℝ) / 4) - CA ≤ zakEnergy d (zakExt d (gaussPhase d)) ∧
      zakEnergy d (zakExt d (gaussPhase d)) ≤
        2 * Real.pi * Real.log (R * (d : ℝ) / 4) + CA + 656 + CO + CQ + CR := by
  have hζ : ∀ p : ℤ × ℤ, ‖zakExt d (gaussPhase d) p‖ = 1 := norm_zakExt_gaussPhase hz hodd
  have hA' := abs_le.mp hA
  have hlow := sum_siteTerms_le_zakEnergy (d := d) (zakExt d (gaussPhase d)) (annulusSites d R)
  have hup := zakEnergy_le_cover (d := d) (zakExt d (gaussPhase d)) R
  have hc : ∑ p ∈ coreSites d, siteTerms d (zakExt d (gaussPhase d)) p ≤ 648 :=
    core_sites_sum_le (d := d) (zakExt d (gaussPhase d)) hζ
  have hk := sum_cornerSites_siteTerms_le (d := d) (zakExt d (gaussPhase d)) hζ
  constructor
  · linarith [hA'.1, hA'.2]
  · linarith [hA'.1, hA'.2]

/-- **J4, [HV₂] from [HZ].** Under `GaussZeroUnique`, for large odd `d`,
`|zakEnergy d (zakExt d (gaussPhase d)) − 2π log d| ≤ C₁`: the field `vortex2` of `TransferHyp`. -/
theorem vortex2_of_zeroUnique (hz : GaussZeroUnique) :
    ∃ C₁ : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      |zakEnergy d (zakExt d (gaussPhase d)) - 2 * Real.pi * Real.log d| ≤ C₁ := by
  obtain ⟨R₀, hR₀, CA, hA⟩ := gauss_annulus_sum
  obtain ⟨CO, hO⟩ := gauss_outer_sum_le hz hR₀
  obtain ⟨CQ, hQ⟩ := gauss_qseam_sum_le hz hR₀
  obtain ⟨CR, hRs⟩ := gauss_rseam_sum_le hz hR₀
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / R₀)
  refine ⟨2 * Real.pi * |Real.log (R₀ / 4)| + |CA| + 656 + |CO| + |CQ| + |CR|, N, ?_⟩
  intro d _ hd hodd
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hNd : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hceil : 6 / R₀ ≤ (d : ℝ) := (hN.trans_le hNd).le
  have h6 : 6 / (d : ℝ) ≤ R₀ := by
    rw [div_le_iff₀ hdpos]
    have h' : 6 ≤ (d : ℝ) * R₀ := (div_le_iff₀ hR₀).mp hceil
    linarith [mul_comm R₀ (d : ℝ)]
  have hA' : |∑ p ∈ annulusSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p -
      2 * Real.pi * Real.log (R₀ * (d : ℝ) / 4)| ≤ CA := hA d R₀ h6 le_rfl
  have hO' : ∑ p ∈ outerSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p ≤ CO := hO d
  have hQ' : ∑ p ∈ qSeamSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p ≤ CQ :=
    hQ d (qSeamSites d R₀) fun p hp => mem_qSeamSites.mp hp
  have hR' : ∑ p ∈ rSeamSites d R₀, siteTerms d (zakExt d (gaussPhase d)) p ≤ CR :=
    hRs d (rSeamSites d R₀) fun p hp => mem_rSeamSites.mp hp
  obtain ⟨hlo, hhi⟩ := zakEnergy_gauss_two_sided_of_parts hz hodd hA' hO' hQ' hR'
  have hlog : Real.log (R₀ * (d : ℝ) / 4) = Real.log d + Real.log (R₀ / 4) := by
    rw [show R₀ * (d : ℝ) / 4 = (d : ℝ) * (R₀ / 4) by ring]
    exact Real.log_mul hdpos.ne' (div_pos hR₀ (by norm_num : (0 : ℝ) < 4)).ne'
  rw [hlog] at hlo hhi
  have hsplit : 2 * Real.pi * (Real.log d + Real.log (R₀ / 4)) =
      2 * Real.pi * Real.log d + 2 * Real.pi * Real.log (R₀ / 4) := by ring
  have h2π : 0 ≤ 2 * Real.pi := by positivity
  have hLL := abs_le.mp (le_refl |Real.log (R₀ / 4)|)
  have hL1 : 2 * Real.pi * Real.log (R₀ / 4) ≤ 2 * Real.pi * |Real.log (R₀ / 4)| :=
    mul_le_mul_of_nonneg_left hLL.2 h2π
  have hL2 : 2 * Real.pi * (-|Real.log (R₀ / 4)|) ≤ 2 * Real.pi * Real.log (R₀ / 4) :=
    mul_le_mul_of_nonneg_left hLL.1 h2π
  have hneg : 2 * Real.pi * (-|Real.log (R₀ / 4)|) = -(2 * Real.pi * |Real.log (R₀ / 4)|) := by
    ring
  have hCA := le_abs_self CA
  have hCO := le_abs_self CO
  have hCQ := le_abs_self CQ
  have hCR := le_abs_self CR
  have hCO' := abs_nonneg CO
  have hCQ' := abs_nonneg CQ
  have hCR' := abs_nonneg CR
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- **J4.** [HZ] and [HWpt] give the inputs `TransferHyp C₁ (698 K²)` of H14 for some `C₁`. -/
theorem transferHyp_of_zeroUnique (hz : GaussZeroUnique) {K : ℝ} (H : PointwisePhaseHyp K) :
    ∃ C₁ : ℝ, TransferHyp C₁ (698 * K ^ 2) := by
  obtain ⟨C₁, hV⟩ := vortex2_of_zeroUnique hz
  exact ⟨C₁, transferHyp_of_pointwise hV H⟩

/-- **J4.** [HZ] alone gives the inputs `GaussianTrialHyp C₁` of H3 for some `C₁`. -/
theorem gaussianTrialHyp_of_zeroUnique (hz : GaussZeroUnique) : ∃ C₁ : ℝ, GaussianTrialHyp C₁ := by
  obtain ⟨C₁, D, hV⟩ := vortex2_of_zeroUnique hz
  refine ⟨C₁, hz, (vortex_iff_zakEnergy C₁).mpr ⟨D, fun d _ hd hodd => ?_⟩⟩
  have h := (abs_le.mp (hV d hd hodd)).2
  linarith

end BLT

end

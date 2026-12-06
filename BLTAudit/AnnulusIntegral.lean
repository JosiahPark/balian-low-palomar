module

public import BLTAudit.Basic

@[expose] public section

/-!
# H16c. The annulus integral of (U10) (§3.2)

Paper §3.2, (U10): the singular Riemann sum `∑ h² / r²` over the grid points with `4h ≤ r < R`
is compared with `∫ dw / |w − z₀|²` over the annulus `4h ≤ |w − z₀| < R`, whose value is
`2π log (R / (4h))`. This file computes that integral, with the zero `z₀` moved to `0` as in G4
(`BLTAudit/SingularCell.lean`):

* `integral_inv_sq_annulus`: for `0 < r₁ ≤ r₂`,
  `∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}, (‖w‖ ^ 2)⁻¹ = 2 * π * Real.log (r₂ / r₁)`.
  This is item H16c, as stated (for `r₁ = r₂` both sides are `0`).

Helper statements:

* `measurableSet_annulus`: the half-open annulus `r₁ ≤ ‖w‖ < r₂` is measurable;
* `annulusBox_subset_target`: for `0 < r₁`, the box `[r₁, r₂) × (−π, π)` of polar coordinates
  lies in the target `(0, ∞) × (−π, π)` of Mathlib's `polarCoord`;
* `polar_annulus_integrand`: on that target, `ρ` times the indicator of the annulus applied to
  `(‖w‖²)⁻¹` at `w = ρ e^{iθ}` is the indicator of the box applied to `ρ⁻¹`;
* `integrableOn_inv_sq_annulus` (not in the roadmap item): for `0 < r₁`, `w ↦ (‖w‖²)⁻¹` is
  integrable on the annulus (it is measurable and bounded by `(r₁²)⁻¹` on a bounded set).

The proof is the change of variables `Complex.integral_comp_polarCoord_symm` of Mathlib applied to
the indicator of the annulus, then `MeasureTheory.setIntegral_prod_mul` on the box and
`∫ ρ in r₁..r₂, ρ⁻¹ = log (r₂ / r₁)` (`integral_inv_of_pos`, as in E2). `volume` is the Lebesgue
measure of `ℂ` (Mathlib's `MeasureSpace ℂ`).

What this file does NOT prove: any comparison of the lattice sum with this integral (that the
squares of distinct grid points overlap only in null sets, the strips of width `O(h)` at the two
circles), which is H16d; (U10) itself; (U7)–(U9); (3.3), [HV] and [HV₂]. It proves nothing toward
[HL], and neither [HU], Proposition 3.1 (U4), Theorem 4.1 nor Theorem 1.1: F4 and H3 keep their
named hypotheses.
-/

noncomputable section

open MeasureTheory

namespace BLT

/-- The half-open annulus `r₁ ≤ ‖w‖ < r₂` of `ℂ` is measurable. -/
theorem measurableSet_annulus (r₁ r₂ : ℝ) :
    MeasurableSet {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} := by
  have h1 : MeasurableSet {w : ℂ | r₁ ≤ ‖w‖} :=
    measurableSet_le measurable_const measurable_norm
  have h2 : MeasurableSet {w : ℂ | ‖w‖ < r₂} :=
    measurableSet_lt measurable_norm measurable_const
  first
    | exact h1.inter h2
    | exact measurable_norm measurableSet_Ico
    | (rw [Set.ofPred_and]; exact h1.inter h2)

/-- For `0 < r₁`, the box `[r₁, r₂) × (−π, π)` lies in the target of `polarCoord`. -/
theorem annulusBox_subset_target {r₁ : ℝ} (r₂ : ℝ) (h₁ : 0 < r₁) :
    Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
  first
    | (intro p hp; exact ⟨lt_of_lt_of_le h₁ hp.1.1, hp.2⟩)
    | (rw [polarCoord_target]
       exact Set.prod_mono (fun x hx => lt_of_lt_of_le h₁ hx.1) (Set.Subset.refl _))

/-- In polar coordinates `w = ρ e^{iθ}`, with `(ρ, θ)` in the target of `polarCoord`: `ρ` times
the indicator of the annulus applied to `(‖w‖²)⁻¹` is the indicator of the box
`[r₁, r₂) × (−π, π)` applied to `ρ⁻¹` (written `ρ⁻¹ * 1`, the form of a product integrand). -/
theorem polar_annulus_integrand (r₁ r₂ : ℝ) {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    p.1 • Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
        (Complex.polarCoord.symm p) =
      Set.indicator (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (fun q : ℝ × ℝ => q.1⁻¹ * 1) p := by
  have hp1 : 0 < p.1 := hp.1
  have hne : p.1 ≠ 0 := hp1.ne'
  have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
  by_cases hmem : r₁ ≤ p.1 ∧ p.1 < r₂
  · have hA : Complex.polarCoord.symm p ∈ {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} :=
      ⟨hmem.1.trans_eq hnorm.symm, hnorm.trans_lt hmem.2⟩
    have hS : p ∈ Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem, hp.2⟩
    have i1 : Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
        (Complex.polarCoord.symm p) = (‖Complex.polarCoord.symm p‖ ^ 2)⁻¹ :=
      Set.indicator_of_mem hA (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
    have i2 : Set.indicator (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (fun q : ℝ × ℝ => q.1⁻¹ * 1) p = p.1⁻¹ * 1 :=
      Set.indicator_of_mem hS (fun q : ℝ × ℝ => q.1⁻¹ * 1)
    have hcalc : p.1 * (p.1 ^ 2)⁻¹ = p.1⁻¹ * 1 := by
      first
        | rw [mul_one, pow_two, mul_inv, mul_inv_cancel_left₀ hne]
        | field_simp
    first
      | (rw [i1, i2, hnorm, smul_eq_mul]; exact hcalc)
      | (rw [i1, i2, hnorm]; simpa using hcalc)
  · have hA : Complex.polarCoord.symm p ∉ {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} :=
      fun h => hmem ⟨h.1.trans_eq hnorm, hnorm.symm.trans_lt h.2⟩
    have hS : p ∉ Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem h.1
    have i1 : Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
        (Complex.polarCoord.symm p) = 0 :=
      Set.indicator_of_notMem hA (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
    have i2 : Set.indicator (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (fun q : ℝ × ℝ => q.1⁻¹ * 1) p = 0 :=
      Set.indicator_of_notMem hS (fun q : ℝ × ℝ => q.1⁻¹ * 1)
    first
      | rw [i1, i2, smul_zero]
      | (rw [i1, i2]; simp)

/-- **H16c, the annulus integral of (U10).** For `0 < r₁ ≤ r₂`,
`∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}, (‖w‖²)⁻¹ = 2π log (r₂ / r₁)`. -/
theorem integral_inv_sq_annulus {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂) :
    ∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}, (‖w‖ ^ 2)⁻¹ =
      2 * Real.pi * Real.log (r₂ / r₁) := by
  have hSm : MeasurableSet (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ico.prod measurableSet_Ioo
  have hsub : Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    annulusBox_subset_target r₂ h₁
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have e1 : ∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}, (‖w‖ ^ 2)⁻¹ =
      ∫ w, Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} (fun w : ℂ => (‖w‖ ^ 2)⁻¹) w :=
    (MeasureTheory.integral_indicator (measurableSet_annulus r₁ r₂)).symm
  have e2 : ∫ w, Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} (fun w : ℂ => (‖w‖ ^ 2)⁻¹) w =
      ∫ p in polarCoord.target, p.1 • Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}
        (fun w : ℂ => (‖w‖ ^ 2)⁻¹) (Complex.polarCoord.symm p) :=
    (Complex.integral_comp_polarCoord_symm
      (Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} (fun w : ℂ => (‖w‖ ^ 2)⁻¹))).symm
  have e3 : ∫ p in polarCoord.target, p.1 • Set.indicator {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}
        (fun w : ℂ => (‖w‖ ^ 2)⁻¹) (Complex.polarCoord.symm p) =
      ∫ p in polarCoord.target, Set.indicator (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (fun q : ℝ × ℝ => q.1⁻¹ * 1) p :=
    MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet
      (fun p hp => polar_annulus_integrand r₁ r₂ hp)
  have e4 : ∫ p in polarCoord.target,
        Set.indicator (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)
          (fun q : ℝ × ℝ => q.1⁻¹ * 1) p =
      ∫ p in polarCoord.target ∩ (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi), p.1⁻¹ * 1 :=
    MeasureTheory.setIntegral_indicator hSm
  have e5 : ∫ p in polarCoord.target ∩ (Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi),
        p.1⁻¹ * 1 = ∫ p in Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1⁻¹ * 1 := by
    rw [Set.inter_eq_self_of_subset_right hsub]
  have e6 : ∫ p in Set.Ico r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1⁻¹ * 1 =
      (∫ x in Set.Ico r₁ r₂, x⁻¹) * ∫ _y in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    first
      | exact MeasureTheory.setIntegral_prod_mul (fun x : ℝ => x⁻¹) (fun _ : ℝ => (1 : ℝ))
          (Set.Ico r₁ r₂) (Set.Ioo (-Real.pi) Real.pi)
      | (rw [MeasureTheory.Measure.volume_eq_prod]
         exact MeasureTheory.setIntegral_prod_mul (fun x : ℝ => x⁻¹) (fun _ : ℝ => (1 : ℝ))
           (Set.Ico r₁ r₂) (Set.Ioo (-Real.pi) Real.pi))
  have a1 : ∫ x in Set.Ico r₁ r₂, x⁻¹ = ∫ x in Set.Ioc r₁ r₂, x⁻¹ :=
    MeasureTheory.integral_Ico_eq_integral_Ioc
  have a2 : ∫ x in r₁..r₂, x⁻¹ = ∫ x in Set.Ioc r₁ r₂, x⁻¹ :=
    intervalIntegral.integral_of_le h₁₂
  have a3 : ∫ x in r₁..r₂, x⁻¹ = Real.log (r₂ / r₁) :=
    integral_inv_of_pos h₁ (lt_of_lt_of_le h₁ h₁₂)
  have e7 : ∫ x in Set.Ico r₁ r₂, x⁻¹ = Real.log (r₂ / r₁) := a1.trans (a2.symm.trans a3)
  have e8 : ∫ _y in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hle, smul_eq_mul]
    ring
  have key : ∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}, (‖w‖ ^ 2)⁻¹ =
      (∫ x in Set.Ico r₁ r₂, x⁻¹) * ∫ _y in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) :=
    e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  rw [key, e7, e8]
  ring

/-- For `0 < r₁`, the function `w ↦ (‖w‖²)⁻¹` is integrable on the annulus `r₁ ≤ ‖w‖ < r₂`: it is
measurable and bounded by `(r₁²)⁻¹` there, and the annulus lies in a closed ball. Not in the
roadmap item. -/
theorem integrableOn_inv_sq_annulus {r₁ : ℝ} (r₂ : ℝ) (h₁ : 0 < r₁) :
    IntegrableOn (fun w : ℂ => (‖w‖ ^ 2)⁻¹) {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} volume := by
  have hmeas : Measurable fun w : ℂ => (‖w‖ ^ 2)⁻¹ := (measurable_norm.pow_const 2).inv
  have hsub : {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} ⊆ Metric.closedBall (0 : ℂ) r₂ := by
    intro w hw
    rw [mem_closedBall_iff_norm, sub_zero]
    exact hw.2.le
  have hfin : volume {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂} < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  have hbound : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ < r₂}, ‖(‖w‖ ^ 2)⁻¹‖ ≤ (r₁ ^ 2)⁻¹ := by
    intro w hw
    have hsq : r₁ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ h₁.le hw.1 2
    have h0 : 0 ≤ (‖w‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact inv_anti₀ (pow_pos h₁ 2) hsq
  exact IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable ((r₁ ^ 2)⁻¹)
    (ae_restrict_of_forall_mem (measurableSet_annulus r₁ r₂) hbound)

end BLT

end

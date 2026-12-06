module

public import BLTAudit.Basic

@[expose] public section

/-!
# G4. Cell step of the singular Riemann sum (U10) (§3.2)

Paper §3.2, before (U10): to each grid point at distance `r ≥ 4h` from the zero `z₀` one
associates its square `Q` of side `h` centred there, and the mean-value bound `|∇(r⁻²)| ≤ C r⁻³`
gives `|∫_Q dw / |w − z₀|² − h² / r²| ≤ C h³ / r³`. This file proves that step with `z₀ = 0`, for
any measurable cell inside the closed ball of radius `h` about the grid point `z`, with `C = 4`:

* `abs_inv_sq_sub_inv_sq_le`: for real `a b h` with `0 < h`, `4h ≤ a` and `|b − a| ≤ h`,
  `|(b²)⁻¹ − (a²)⁻¹| ≤ 4h / a³` (then `3a/4 ≤ b`, and `a (a + b) ≤ 4 b²`);
* `norm_mem_Icc_of_cell`: for `z w : ℂ` with `4h ≤ ‖z‖` and `‖w − z‖ ≤ h`,
  `3‖z‖/4 ≤ ‖w‖ ≤ 5‖z‖/4` (no sign condition on `h`);
* `inv_sq_cell`: for `z w : ℂ` and `0 < h` with `4h ≤ ‖z‖` and `‖w − z‖ ≤ h`,
  `|(‖w‖²)⁻¹ − (‖z‖²)⁻¹| ≤ 4h / ‖z‖³`;
* `integrableOn_inv_sq_cell`: `w ↦ (‖w‖²)⁻¹` is integrable on a measurable `Q ⊆ closedBall z h`
  of finite volume (it is measurable and bounded there);
* `setIntegral_inv_sq_cell`: for a measurable `Q ⊆ Metric.closedBall z h` with `volume Q < ⊤`,
  `|∫ w in Q, (‖w‖²)⁻¹ − (volume Q).toReal * (‖z‖²)⁻¹| ≤ 4h / ‖z‖³ * (volume Q).toReal`.
  This is item G4. For a cell of measure `h²` the right side is `4h³ / ‖z‖³`.

Not in the roadmap item:

* `setIntegral_inv_sq_cell_of_subset`: the same bound without the hypothesis `volume Q < ⊤`,
  which follows from `Q ⊆ closedBall z h`.
* `gridSquare z h`: the closed square of side `h` centred at `z` (real and imaginary parts within
  `h / 2` of those of `z`; `mem_gridSquare`). The item states as a remark that it lies in
  `closedBall z h` and has measure `h²`; here these are `gridSquare_subset_closedBall`,
  `measurableSet_gridSquare` and `volume_gridSquare` (for `0 ≤ h`, from Mathlib's
  `Complex.volume_preserving_equiv_real_prod` and `Real.volume_Icc`).
* `setIntegral_inv_sq_gridSquare`: for `0 < h` and `4h ≤ ‖z‖`,
  `|∫ w in gridSquare z h, (‖w‖²)⁻¹ − h² / ‖z‖²| ≤ 4h³ / ‖z‖³`: the displayed inequality of the
  paper for one grid square, with `z₀ = 0` and `C = 4`.

`volume` is the Lebesgue measure of `ℂ` (Mathlib's `MeasureSpace ℂ`).

What this file does NOT prove: anything about the family of grid squares (that the squares of
distinct grid points overlap only in null sets, or how many lie in a shell); the shell count that
makes the sum of the errors `O(1)`; the strips at the two circles; the value `2π log (R / 4h)` of
the integral over the annulus; (U10) itself; (U7)–(U9). It proves nothing toward [HL], and
neither [HU], Proposition 3.1 (U4), Theorem 4.1 nor Theorem 1.1: F4 and H3 keep [HU] as a named
hypothesis.
-/

noncomputable section

open MeasureTheory

namespace BLT

/-- Real arithmetic of the cell step: if `0 < h`, `4h ≤ a` and `|b − a| ≤ h`, then
`|(b²)⁻¹ − (a²)⁻¹| ≤ 4h / a³`. -/
theorem abs_inv_sq_sub_inv_sq_le {a b h : ℝ} (hh : 0 < h) (ha : 4 * h ≤ a) (hab : |b - a| ≤ h) :
    |(b ^ 2)⁻¹ - (a ^ 2)⁻¹| ≤ 4 * h / a ^ 3 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab
  have ha0 : 0 < a := by linarith
  have hb34 : 3 / 4 * a ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hsum : 0 < a + b := by linarith
  have ha2 : 0 < a ^ 2 := pow_pos ha0 2
  have hb2 : 0 < b ^ 2 := pow_pos hb0 2
  have ha3 : 0 < a ^ 3 := pow_pos ha0 3
  have hu : (a ^ 2)⁻¹ * a ^ 2 = 1 := inv_mul_cancel₀ ha2.ne'
  have hv : (b ^ 2)⁻¹ * b ^ 2 = 1 := inv_mul_cancel₀ hb2.ne'
  have hD : ((b ^ 2)⁻¹ - (a ^ 2)⁻¹) * (a ^ 2 * b ^ 2) = (a - b) * (a + b) := by
    linear_combination a ^ 2 * hv - b ^ 2 * hu
  have e1 : |((b ^ 2)⁻¹ - (a ^ 2)⁻¹) * (a ^ 2 * b ^ 2)| =
      |(b ^ 2)⁻¹ - (a ^ 2)⁻¹| * (a ^ 2 * b ^ 2) := by
    rw [abs_mul, abs_of_pos (mul_pos ha2 hb2)]
  have e2 : |(a - b) * (a + b)| = |a - b| * (a + b) := by
    rw [abs_mul, abs_of_pos hsum]
  have habs : |(b ^ 2)⁻¹ - (a ^ 2)⁻¹| * (a ^ 2 * b ^ 2) = |a - b| * (a + b) := by
    rw [← e1, hD, e2]
  have hle : |a - b| ≤ h := by
    rw [abs_sub_comm]
    exact hab
  have hq : a * (a + b) ≤ 4 * b ^ 2 := by
    have hp : 0 ≤ (b - 3 / 4 * a) * (4 * b + 2 * a) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hp, sq_nonneg a]
  have hstep : |a - b| * ((a + b) * a) ≤ h * ((a + b) * a) :=
    mul_le_mul_of_nonneg_right hle (mul_nonneg hsum.le ha0.le)
  have hstep2 : h * (a * (a + b)) ≤ h * (4 * b ^ 2) := mul_le_mul_of_nonneg_left hq hh.le
  have hmain : |(b ^ 2)⁻¹ - (a ^ 2)⁻¹| * a ^ 3 * b ^ 2 ≤ 4 * h * b ^ 2 := by
    have e3 : |(b ^ 2)⁻¹ - (a ^ 2)⁻¹| * a ^ 3 * b ^ 2 =
        |(b ^ 2)⁻¹ - (a ^ 2)⁻¹| * (a ^ 2 * b ^ 2) * a := by ring
    rw [e3, habs]
    linarith [hstep, hstep2]
  rw [le_div_iff₀ ha3]
  exact le_of_mul_le_mul_right hmain hb2

/-- A point `w` of the closed ball of radius `h` about `z`, with `4h ≤ ‖z‖`, has
`3‖z‖/4 ≤ ‖w‖ ≤ 5‖z‖/4`. -/
theorem norm_mem_Icc_of_cell {z w : ℂ} {h : ℝ} (hz : 4 * h ≤ ‖z‖) (hw : ‖w - z‖ ≤ h) :
    3 / 4 * ‖z‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 4 * ‖z‖ := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((abs_norm_sub_norm_le w z).trans hw)
  constructor <;> linarith

/-- **G4, the cell step, pointwise.** For `z w : ℂ` and `0 < h` with `4h ≤ ‖z‖` and
`‖w − z‖ ≤ h`, `|(‖w‖²)⁻¹ − (‖z‖²)⁻¹| ≤ 4h / ‖z‖³`. -/
theorem inv_sq_cell {z w : ℂ} {h : ℝ} (hh : 0 < h) (hz : 4 * h ≤ ‖z‖) (hw : ‖w - z‖ ≤ h) :
    |(‖w‖ ^ 2)⁻¹ - (‖z‖ ^ 2)⁻¹| ≤ 4 * h / ‖z‖ ^ 3 :=
  abs_inv_sq_sub_inv_sq_le hh hz ((abs_norm_sub_norm_le w z).trans hw)

/-- On a measurable cell `Q ⊆ closedBall z h` of finite volume, with `0 < h` and `4h ≤ ‖z‖`, the
function `w ↦ (‖w‖²)⁻¹` is integrable: it is measurable and bounded by
`4h / ‖z‖³ + (‖z‖²)⁻¹` on `Q`. -/
theorem integrableOn_inv_sq_cell {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : 4 * h ≤ ‖z‖) {Q : Set ℂ}
    (hQm : MeasurableSet Q) (hQ : Q ⊆ Metric.closedBall z h) (hQfin : volume Q < ⊤) :
    IntegrableOn (fun w : ℂ => (‖w‖ ^ 2)⁻¹) Q volume := by
  have hmeas : Measurable fun w : ℂ => (‖w‖ ^ 2)⁻¹ := (measurable_norm.pow_const 2).inv
  have hc0 : 0 ≤ (‖z‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hbound : ∀ w ∈ Q, ‖(‖w‖ ^ 2)⁻¹‖ ≤ 4 * h / ‖z‖ ^ 3 + (‖z‖ ^ 2)⁻¹ := by
    intro w hw
    have hcell : |(‖w‖ ^ 2)⁻¹ - (‖z‖ ^ 2)⁻¹| ≤ 4 * h / ‖z‖ ^ 3 :=
      inv_sq_cell hh hz (mem_closedBall_iff_norm.mp (hQ hw))
    obtain ⟨hlo, hhi⟩ := abs_le.mp hcell
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact IntegrableOn.of_bound hQfin hmeas.aestronglyMeasurable
    (4 * h / ‖z‖ ^ 3 + (‖z‖ ^ 2)⁻¹) (ae_restrict_of_forall_mem hQm hbound)

/-- **G4, the cell step of the singular Riemann sum.** For `0 < h`, `4h ≤ ‖z‖` and a measurable
`Q ⊆ closedBall z h` of finite volume,
`|∫ w in Q, (‖w‖²)⁻¹ − (volume Q).toReal * (‖z‖²)⁻¹| ≤ 4h / ‖z‖³ * (volume Q).toReal`. -/
theorem setIntegral_inv_sq_cell {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : 4 * h ≤ ‖z‖) {Q : Set ℂ}
    (hQm : MeasurableSet Q) (hQ : Q ⊆ Metric.closedBall z h) (hQfin : volume Q < ⊤) :
    |(∫ w in Q, (‖w‖ ^ 2)⁻¹) - (volume Q).toReal * (‖z‖ ^ 2)⁻¹| ≤
      4 * h / ‖z‖ ^ 3 * (volume Q).toReal := by
  have hint : IntegrableOn (fun w : ℂ => (‖w‖ ^ 2)⁻¹) Q volume :=
    integrableOn_inv_sq_cell hh hz hQm hQ hQfin
  have hconst : IntegrableOn (fun _ : ℂ => (‖z‖ ^ 2)⁻¹) Q volume :=
    IntegrableOn.of_bound hQfin aestronglyMeasurable_const ‖(‖z‖ ^ 2)⁻¹‖
      (Filter.Eventually.of_forall fun _ => le_rfl)
  have hsub : ∫ w in Q, ((‖w‖ ^ 2)⁻¹ - (‖z‖ ^ 2)⁻¹) =
      (∫ w in Q, (‖w‖ ^ 2)⁻¹) - ∫ _w in Q, (‖z‖ ^ 2)⁻¹ :=
    integral_sub hint hconst
  have hcst : ∫ _w in Q, (‖z‖ ^ 2)⁻¹ = (volume Q).toReal * (‖z‖ ^ 2)⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hnorm : ‖∫ w in Q, ((‖w‖ ^ 2)⁻¹ - (‖z‖ ^ 2)⁻¹)‖ ≤
      4 * h / ‖z‖ ^ 3 * (volume Q).toReal := by
    have hC : ∀ w ∈ Q, ‖(‖w‖ ^ 2)⁻¹ - (‖z‖ ^ 2)⁻¹‖ ≤ 4 * h / ‖z‖ ^ 3 := by
      intro w hw
      rw [Real.norm_eq_abs]
      exact inv_sq_cell hh hz (mem_closedBall_iff_norm.mp (hQ hw))
    have hle := norm_setIntegral_le_of_norm_le_const hQfin hC
    rw [measureReal_def] at hle
    exact hle
  rw [← hcst, ← hsub, ← Real.norm_eq_abs]
  exact hnorm

/-- The cell step without the hypothesis `volume Q < ⊤`: a subset of a closed ball of `ℂ` has
finite volume. Not in the roadmap item. -/
theorem setIntegral_inv_sq_cell_of_subset {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : 4 * h ≤ ‖z‖)
    {Q : Set ℂ} (hQm : MeasurableSet Q) (hQ : Q ⊆ Metric.closedBall z h) :
    |(∫ w in Q, (‖w‖ ^ 2)⁻¹) - (volume Q).toReal * (‖z‖ ^ 2)⁻¹| ≤
      4 * h / ‖z‖ ^ 3 * (volume Q).toReal := by
  have hfin : volume Q < ⊤ := lt_of_le_of_lt (measure_mono hQ) measure_closedBall_lt_top
  exact setIntegral_inv_sq_cell hh hz hQm hQ hfin

/-- The closed square of side `h` centred at `z`: the complex numbers whose real and imaginary
parts are within `h / 2` of those of `z`. Not in the roadmap item. -/
def gridSquare (z : ℂ) (h : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc (z.re - h / 2) (z.re + h / 2) ×ˢ Set.Icc (z.im - h / 2) (z.im + h / 2))

/-- Membership in the grid square. -/
theorem mem_gridSquare {z w : ℂ} {h : ℝ} :
    w ∈ gridSquare z h ↔ |w.re - z.re| ≤ h / 2 ∧ |w.im - z.im| ≤ h / 2 := by
  have key : w ∈ gridSquare z h ↔
      (z.re - h / 2 ≤ w.re ∧ w.re ≤ z.re + h / 2) ∧
        (z.im - h / 2 ≤ w.im ∧ w.im ≤ z.im + h / 2) := Iff.rfl
  rw [key, abs_le, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The grid square is measurable. -/
theorem measurableSet_gridSquare (z : ℂ) (h : ℝ) : MeasurableSet (gridSquare z h) := by
  unfold gridSquare
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

/-- The square of side `h` centred at `z` lies in the closed ball of radius `h` about `z`. -/
theorem gridSquare_subset_closedBall (z : ℂ) (h : ℝ) :
    gridSquare z h ⊆ Metric.closedBall z h := by
  intro w hw
  obtain ⟨h1, h2⟩ := mem_gridSquare.mp hw
  have h3 : ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| := Complex.norm_le_abs_re_add_abs_im (w - z)
  rw [Complex.sub_re, Complex.sub_im] at h3
  rw [mem_closedBall_iff_norm]
  linarith

/-- The square of side `h ≥ 0` has measure `h²`. -/
theorem volume_gridSquare (z : ℂ) {h : ℝ} (hh : 0 ≤ h) :
    volume (gridSquare z h) = ENNReal.ofReal (h ^ 2) := by
  have hx : z.re + h / 2 - (z.re - h / 2) = h := by ring
  have hy : z.im + h / 2 - (z.im - h / 2) = h := by ring
  have hpre : volume (gridSquare z h) =
      (volume : Measure (ℝ × ℝ))
        (Set.Icc (z.re - h / 2) (z.re + h / 2) ×ˢ Set.Icc (z.im - h / 2) (z.im + h / 2)) :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  have hprod : (volume : Measure (ℝ × ℝ))
        (Set.Icc (z.re - h / 2) (z.re + h / 2) ×ˢ Set.Icc (z.im - h / 2) (z.im + h / 2)) =
      volume (Set.Icc (z.re - h / 2) (z.re + h / 2)) *
        volume (Set.Icc (z.im - h / 2) (z.im + h / 2)) := Measure.prod_prod _ _
  rw [hpre, hprod, Real.volume_Icc, Real.volume_Icc, hx, hy, ← ENNReal.ofReal_mul hh, ← sq]

/-- **The cell step for a grid square.** For `0 < h` and `4h ≤ ‖z‖`, the square `Q` of side `h`
centred at `z` satisfies `|∫ w in Q, (‖w‖²)⁻¹ − h² / ‖z‖²| ≤ 4h³ / ‖z‖³`: the displayed
inequality before (U10), with `z₀ = 0` and `C = 4`. Not in the roadmap item. -/
theorem setIntegral_inv_sq_gridSquare {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : 4 * h ≤ ‖z‖) :
    |(∫ w in gridSquare z h, (‖w‖ ^ 2)⁻¹) - h ^ 2 / ‖z‖ ^ 2| ≤ 4 * h ^ 3 / ‖z‖ ^ 3 := by
  have h1 := setIntegral_inv_sq_cell_of_subset hh hz (measurableSet_gridSquare z h)
    (gridSquare_subset_closedBall z h)
  have hvol : (volume (gridSquare z h)).toReal = h ^ 2 := by
    rw [volume_gridSquare z hh.le, ENNReal.toReal_ofReal (sq_nonneg h)]
  have e1 : h ^ 2 * (‖z‖ ^ 2)⁻¹ = h ^ 2 / ‖z‖ ^ 2 := (div_eq_mul_inv _ _).symm
  have e2 : 4 * h / ‖z‖ ^ 3 * h ^ 2 = 4 * h ^ 3 / ‖z‖ ^ 3 := by ring
  rw [hvol, e1, e2] at h1
  exact h1

end BLT

end

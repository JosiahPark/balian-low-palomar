module

public import BLTAudit.Basic
public import BLTAudit.SingularCell
public import BLTAudit.VortexGridSum

@[expose] public section

/-!
# H16da. Null overlaps of the grid squares (§3.2, before (U10))

Paper §3.2, before (U10): "Associate to each included grid point its square `Q_{m,n}` of side `h`
centered there"; the sum of the integrals of `r⁻²` over the squares is then read as the integral
over their union. That uses that the squares of distinct grid points overlap only in null sets.
Here `h = 1/d`, `gridPt` is the grid point of H16a (`BLTAudit/VortexGridSum.lean`),
`z₀ = zakZeroPt`, `gridSquare` is the closed square of G4 (`BLTAudit/SingularCell.lean`) and
`Q p = gridSquare (gridPt p.1 p.2 − z₀) (1/d)` for a grid index `p : ZMod d × ZMod d`. Proved
here, for every `d ≥ 1` (oddness of `d` is not used):

* `setIntegral_biUnion_gridSquare`: for a finset `S` of grid indices and `f : ℂ → ℝ` integrable
  on `Q p` for every `p ∈ S`, `∫ w in ⋃ p ∈ S, Q p, f w = ∑ p ∈ S, ∫ w in Q p, f w`.
  This is item H16da, as stated.

Steps:

* `mem_reImBox`, `volume_reImBox`: a closed box `[a, b] × [a', b']` of `ℂ` (a preimage under
  `Complex.measurableEquivRealProd`) has Lebesgue measure `(b − a)(b' − a')`; hence
  `volume_reImBox_re_eq_zero`, `volume_reImBox_im_eq_zero`: a box with `a = b` or `a' = b'` is
  a null set (the roadmap item suggests `{c} ×ˢ univ`; a degenerate box is used instead);
* `volume_gridSquare_inter_eq_zero`: for `z z' : ℂ` and `h : ℝ` with
  `h ≤ |z.re − z'.re| ∨ h ≤ |z.im − z'.im|`, `volume (gridSquare z h ∩ gridSquare z' h) = 0`
  (the intersection lies in a degenerate box; no sign condition on `h` is needed);
* `one_le_abs_natCast_sub`: distinct natural numbers are at distance at least `1`;
* `gridPt_re`, `gridPt_im`: `gridPt q r` has real part `(−q).val / d` and imaginary part
  `−(r.val / d)`;
* `gridPt_sep`: for `p ≠ p'` the real parts or the imaginary parts of the two grid points differ
  by at least `1/d`; `volume_gridCell_inter_eq_zero`: so `volume (Q p ∩ Q p') = 0`;
* `setIntegral_biUnion_of_null_inter`: for any measure, `∫` over a finite union of measurable
  sets with pairwise null intersections is the sum of the integrals (induction on the finset
  with Mathlib's `MeasureTheory.setIntegral_union₀`).

Not in the roadmap item:

* `setIntegral_biUnion_gridSquare_inv_sq`: the case `f w = (‖w‖²)⁻¹` for a set `S` of grid
  indices with `4/d ≤ ‖gridPt − z₀‖` on `S`; the integrability on each square is
  `integrableOn_inv_sq_cell` of G4. This is the form in which (U10) uses the step.

`volume` is the Lebesgue measure of `ℂ` (Mathlib's `MeasureSpace ℂ`).

What this file does NOT prove: which points the union of the squares contains (the strips of
width `O(h)` at the two circles, H16db); any comparison of the lattice sum `∑ h² / r²` with the
annulus integral of H16c; (U10) itself (H16dc); (U7)–(U9); the statement `vortex_grid_sum` of
roadmap item H16; (3.3), [HV], [HV₂] and [HW]. It proves nothing toward [HL], and neither [HU],
Proposition 3.1 (U4), Theorem 4.1 nor Theorem 1.1: F4, H3 and H14 keep their named hypotheses.
-/

noncomputable section

open MeasureTheory

namespace BLT

/-- Membership in a closed box of `ℂ` with sides parallel to the axes. -/
theorem mem_reImBox {a b a' b' : ℝ} {w : ℂ} :
    w ∈ Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc a' b') ↔
      (a ≤ w.re ∧ w.re ≤ b) ∧ (a' ≤ w.im ∧ w.im ≤ b') := Iff.rfl

/-- The Lebesgue measure of the box `[a, b] × [a', b']` of `ℂ`. -/
theorem volume_reImBox (a b a' b' : ℝ) :
    volume (Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc a' b')) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (b' - a') := by
  have hpre : volume (Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc a' b')) =
      (volume : Measure (ℝ × ℝ)) (Set.Icc a b ×ˢ Set.Icc a' b') :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  have hprod : (volume : Measure (ℝ × ℝ)) (Set.Icc a b ×ˢ Set.Icc a' b') =
      volume (Set.Icc a b) * volume (Set.Icc a' b') := Measure.prod_prod _ _
  rw [hpre, hprod, Real.volume_Icc, Real.volume_Icc]

/-- A box that is degenerate in the real direction is a null set. -/
theorem volume_reImBox_re_eq_zero (c a' b' : ℝ) :
    volume (Complex.measurableEquivRealProd ⁻¹' (Set.Icc c c ×ˢ Set.Icc a' b')) = 0 := by
  rw [volume_reImBox, sub_self c, ENNReal.ofReal_zero, zero_mul]

/-- A box that is degenerate in the imaginary direction is a null set. -/
theorem volume_reImBox_im_eq_zero (a b c : ℝ) :
    volume (Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c c)) = 0 := by
  rw [volume_reImBox, sub_self c, ENNReal.ofReal_zero, mul_zero]

/-- Two squares of side `h` whose centres differ by at least `h` in the real or in the imaginary
part overlap in a null set. -/
theorem volume_gridSquare_inter_eq_zero {h : ℝ} {z z' : ℂ}
    (hsep : h ≤ |z.re - z'.re| ∨ h ≤ |z.im - z'.im|) :
    volume (gridSquare z h ∩ gridSquare z' h) = 0 := by
  rcases hsep with hre | him
  · have hsub : gridSquare z h ∩ gridSquare z' h ⊆ Complex.measurableEquivRealProd ⁻¹'
        (Set.Icc ((z.re + z'.re) / 2) ((z.re + z'.re) / 2) ×ˢ
          Set.Icc (z.im - h / 2) (z.im + h / 2)) := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_gridSquare.mp hw.1
      obtain ⟨h3, _⟩ := mem_gridSquare.mp hw.2
      obtain ⟨a1, a2⟩ := abs_le.mp h1
      obtain ⟨a3, a4⟩ := abs_le.mp h3
      obtain ⟨b1, b2⟩ := abs_le.mp h2
      refine mem_reImBox.mpr ⟨?_, by linarith, by linarith⟩
      rcases le_abs.mp hre with hc | hc
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    exact measure_mono_null hsub (volume_reImBox_re_eq_zero _ _ _)
  · have hsub : gridSquare z h ∩ gridSquare z' h ⊆ Complex.measurableEquivRealProd ⁻¹'
        (Set.Icc (z.re - h / 2) (z.re + h / 2) ×ˢ
          Set.Icc ((z.im + z'.im) / 2) ((z.im + z'.im) / 2)) := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_gridSquare.mp hw.1
      obtain ⟨_, h4⟩ := mem_gridSquare.mp hw.2
      obtain ⟨a1, a2⟩ := abs_le.mp h1
      obtain ⟨b1, b2⟩ := abs_le.mp h2
      obtain ⟨b3, b4⟩ := abs_le.mp h4
      refine mem_reImBox.mpr ⟨⟨by linarith, by linarith⟩, ?_⟩
      rcases le_abs.mp him with hc | hc
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    exact measure_mono_null hsub (volume_reImBox_im_eq_zero _ _ _)

/-- Distinct natural numbers are at distance at least `1`. -/
theorem one_le_abs_natCast_sub {a b : ℕ} (hab : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h1 : a + 1 ≤ b := by omega
    have h2 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by linarith
    rw [abs_sub_comm]
    exact h3.trans (le_abs_self _)
  · exact absurd heq hab
  · have h1 : b + 1 ≤ a := by omega
    have h2 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by linarith
    exact h3.trans (le_abs_self _)

/-- **Additivity over a finite union with null overlaps.** For measurable sets `Q i`, `i ∈ S`,
with pairwise null intersections, and `f` integrable on each of them, the integral of `f` over
the union is the sum of the integrals. -/
theorem setIntegral_biUnion_of_null_inter {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (Q : ι → Set α) (f : α → ℝ) (hm : ∀ i ∈ S, MeasurableSet (Q i))
    (hnull : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → μ (Q i ∩ Q j) = 0)
    (hf : ∀ i ∈ S, IntegrableOn f (Q i) μ) :
    ∫ x in ⋃ i ∈ S, Q i, f x ∂μ = ∑ i ∈ S, ∫ x in Q i, f x ∂μ := by
  classical
  revert hm hnull hf
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    simp
  | insert a s ha ih =>
    intro hm hnull hf
    have hm' : ∀ i ∈ s, MeasurableSet (Q i) := fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hnull' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (Q i ∩ Q j) = 0 := fun i hi j hj hij =>
      hnull i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hf' : ∀ i ∈ s, IntegrableOn f (Q i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsub : (Q a ∩ ⋃ i ∈ s, Q i) ⊆ ⋃ i ∈ s, Q a ∩ Q i := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx.2
      exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_inter hx.1 hxi⟩
    have hzero : ∑ i ∈ s, μ (Q a ∩ Q i) = 0 := Finset.sum_eq_zero fun i hi =>
      hnull a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    have hle : μ (⋃ i ∈ s, Q a ∩ Q i) ≤ 0 :=
      (measure_biUnion_finset_le (μ := μ) s fun i => Q a ∩ Q i).trans hzero.le
    have hU : μ (⋃ i ∈ s, Q a ∩ Q i) = 0 := by
      first
        | exact nonpos_iff_eq_zero.mp hle
        | exact le_antisymm hle bot_le
        | simpa using hle
    have hae0 : μ (Q a ∩ ⋃ i ∈ s, Q i) = 0 := measure_mono_null hsub hU
    have hae : AEDisjoint μ (Q a) (⋃ i ∈ s, Q i) := hae0
    have hins : (⋃ i ∈ insert a s, Q i) = Q a ∪ ⋃ i ∈ s, Q i :=
      Finset.set_biUnion_insert a s Q
    rw [hins, Finset.sum_insert ha,
      setIntegral_union₀ hae (Finset.measurableSet_biUnion s hm').nullMeasurableSet
        (hf a (Finset.mem_insert_self a s)) (integrableOn_finset_iUnion.mpr hf'),
      ih hm' hnull' hf']

variable {d : ℕ} [NeZero d]

/-- The real part of the grid point `gridPt q r` is `(−q).val / d`. -/
theorem gridPt_re (q r : ZMod d) : (gridPt q r).re = ((-q).val : ℝ) / (d : ℝ) := by
  first
    | (simp only [gridPt, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring)
    | simp [gridPt]

/-- The imaginary part of the grid point `gridPt q r` is `−(r.val / d)`. -/
theorem gridPt_im (q r : ZMod d) : (gridPt q r).im = -((r.val : ℝ) / (d : ℝ)) := by
  first
    | (simp only [gridPt, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring)
    | simp [gridPt]

/-- Distinct grid points differ by at least `1/d` in the real or in the imaginary part. -/
theorem gridPt_sep {p p' : ZMod d × ZMod d} (hp : p ≠ p') :
    1 / (d : ℝ) ≤ |(gridPt p.1 p.2).re - (gridPt p'.1 p'.2).re| ∨
      1 / (d : ℝ) ≤ |(gridPt p.1 p.2).im - (gridPt p'.1 p'.2).im| := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have key : ∀ a b : ℕ, a ≠ b → 1 / (d : ℝ) ≤ |(a : ℝ) / (d : ℝ) - (b : ℝ) / (d : ℝ)| := by
    intro a b hab
    rw [← sub_div, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (one_le_abs_natCast_sub hab) hd.le
  by_cases h1 : p.1 = p'.1
  · right
    have h2 : p.2 ≠ p'.2 := fun h2 => hp (Prod.ext h1 h2)
    have hv : p.2.val ≠ p'.2.val := fun h => h2 (ZMod.val_injective d h)
    have e : (gridPt p.1 p.2).im - (gridPt p'.1 p'.2).im =
        -((p.2.val : ℝ) / (d : ℝ) - (p'.2.val : ℝ) / (d : ℝ)) := by
      rw [gridPt_im, gridPt_im]
      ring
    rw [e, abs_neg]
    exact key _ _ hv
  · left
    have hv : (-p.1).val ≠ (-p'.1).val := fun h =>
      h1 (neg_injective (ZMod.val_injective d h))
    rw [gridPt_re, gridPt_re]
    exact key _ _ hv

/-- The squares of two distinct grid points overlap in a null set. -/
theorem volume_gridCell_inter_eq_zero {p p' : ZMod d × ZMod d} (hp : p ≠ p') :
    volume (gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)) ∩
      gridSquare (gridPt p'.1 p'.2 - zakZeroPt) (1 / (d : ℝ))) = 0 := by
  have hre : (gridPt p.1 p.2 - zakZeroPt).re - (gridPt p'.1 p'.2 - zakZeroPt).re =
      (gridPt p.1 p.2).re - (gridPt p'.1 p'.2).re := by
    simp only [Complex.sub_re]
    ring
  have him : (gridPt p.1 p.2 - zakZeroPt).im - (gridPt p'.1 p'.2 - zakZeroPt).im =
      (gridPt p.1 p.2).im - (gridPt p'.1 p'.2).im := by
    simp only [Complex.sub_im]
    ring
  refine volume_gridSquare_inter_eq_zero ?_
  rw [hre, him]
  exact gridPt_sep hp

/-- **H16da.** The integral over a finite union of grid squares is the sum of the integrals over
the squares: the squares of distinct grid points overlap only in null sets. -/
theorem setIntegral_biUnion_gridSquare (S : Finset (ZMod d × ZMod d)) (f : ℂ → ℝ)
    (hf : ∀ p ∈ S,
      IntegrableOn f (gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ))) volume) :
    ∫ w in ⋃ p ∈ S, gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), f w =
      ∑ p ∈ S, ∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), f w :=
  setIntegral_biUnion_of_null_inter S
    (fun p : ZMod d × ZMod d => gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ))) f
    (fun _ _ => measurableSet_gridSquare _ _)
    (fun _ _ _ _ hpp' => volume_gridCell_inter_eq_zero hpp') hf

/-- The case `f w = (‖w‖²)⁻¹` on grid squares at distance at least `4h` from `z₀`, where the
integrability is the cell bound of G4. Not in the roadmap item. -/
theorem setIntegral_biUnion_gridSquare_inv_sq (S : Finset (ZMod d × ZMod d))
    (hS : ∀ p ∈ S, 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖) :
    ∫ w in ⋃ p ∈ S, gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹ =
      ∑ p ∈ S, ∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹ := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  refine setIntegral_biUnion_gridSquare S (fun w : ℂ => (‖w‖ ^ 2)⁻¹) fun p hp => ?_
  have h4 : 4 * (1 / (d : ℝ)) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ := by
    rw [mul_one_div]
    exact hS p hp
  have hsub := gridSquare_subset_closedBall (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ))
  exact integrableOn_inv_sq_cell h1d h4 (measurableSet_gridSquare _ _) hsub
    (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)

end BLT

end

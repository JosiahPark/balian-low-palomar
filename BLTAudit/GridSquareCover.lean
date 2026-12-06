module

public import BLTAudit.Basic
public import BLTAudit.SingularCell
public import BLTAudit.VortexGridSum
public import BLTAudit.GridSquareUnion

@[expose] public section

/-!
# H16db. The strips at the two circles (§3.2, before (U10))

Paper §3.2, before (U10): the union of the squares `Q_{m,n}` of the included grid points
`4h ≤ r_{m,n} < R` "differs from the annulus only in strips of width `O(h)` at the two circles".
Here `h = 1/d`, `gridPt` is the grid point of H16a (`BLTAudit/VortexGridSum.lean`),
`z₀ = zakZeroPt`, `ρ p = ‖gridPt p.1 p.2 − z₀‖`, `gridSquare` is the closed square of G4
(`BLTAudit/SingularCell.lean`) and `Q p = gridSquare (gridPt p.1 p.2 − z₀) (1/d)` for a grid
index `p : ZMod d × ZMod d`. Proved here (oddness of `d` is not used):

* `annulusSites d R`: the finset of the grid indices `p` with `4/d ≤ ρ p ∧ ρ p < R`
  (a definition, with `mem_annulusSites`);
* `annulus_subset_biUnion_gridSquare`: for `3 ≤ d` and `R ≤ 1/4`,
  `{w | 5/d ≤ ‖w‖ ∧ ‖w‖ < R − 1/d} ⊆ ⋃ p ∈ annulusSites d R, Q p`;
* `biUnion_gridSquare_subset_annulus`: for every `d ≥ 1` and every real `R`,
  `⋃ p ∈ annulusSites d R, Q p ⊆ {w | 3/d ≤ ‖w‖ ∧ ‖w‖ < R + 1/d}`.

These two inclusions are item H16db, as stated. Steps:

* `zakZeroPt_re`, `zakZeroPt_im`, `gridPt_sub_zakZeroPt_re`, `gridPt_sub_zakZeroPt_im`: the
  centre of `Q p` is `((−p.1).val / d − 1/2) + (1/2 − p.2.val / d) i`;
* `exists_nat_div_near`: for `3 ≤ n`, a real `t ∈ [1/4, 3/4]` is within `1/(2n)` of `a/n` for a
  natural number `a < n` (namely `a = ⌊t n + 1/2⌋₊`);
* `exists_gridSquare_mem`: for `3 ≤ d` and `‖w‖ ≤ 1/4` there is `p` with `w ∈ Q p`
  (`(−p.1).val = ⌊(w.re + 1/2) d + 1/2⌋₊` and `p.2.val = ⌊(1/2 − w.im) d + 1/2⌋₊`).

Both inclusions then follow from `gridSquare_subset_closedBall` of G4 (a point of `Q p` is
within `1/d` of the centre of `Q p`) and the triangle inequality.

What this file does NOT prove: any integral or any sum. The comparison of the lattice sum
`∑ h² / ρ²` with the annulus integral of H16c, that is (U10), is item H16dc; (U7)–(U9), the
statement `vortex_grid_sum` of roadmap item H16, (3.3), [HV], [HV₂] and [HW] are not proved. It
proves nothing toward [HL], and neither [HU], Proposition 3.1 (U4), Theorem 4.1 nor Theorem 1.1:
F4, H3 and H14 keep their named hypotheses.
-/

noncomputable section

namespace BLT

/-- The real part of the Gaussian Zak zero point `z₀ = 1/2 − i/2`. -/
theorem zakZeroPt_re : zakZeroPt.re = 1 / 2 := by
  first
    | (simp only [zakZeroPt, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring)
    | simp [zakZeroPt]

/-- The imaginary part of the Gaussian Zak zero point `z₀ = 1/2 − i/2`. -/
theorem zakZeroPt_im : zakZeroPt.im = -(1 / 2) := by
  first
    | (simp only [zakZeroPt, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring)
    | simp [zakZeroPt]

/-- For `3 ≤ n`, a real `t ∈ [1/4, 3/4]` is within `1/(2n)` of `a/n` for a natural `a < n`. -/
theorem exists_nat_div_near {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    ∃ a : ℕ, a < n ∧ |t - (a : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) / 2 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hx0 : 0 ≤ t * (n : ℝ) + 1 / 2 :=
    add_nonneg (mul_nonneg (by linarith) hn0.le) (by norm_num)
  obtain ⟨a, hA, hB⟩ :
      ∃ a : ℕ, (a : ℝ) ≤ t * (n : ℝ) + 1 / 2 ∧ t * (n : ℝ) + 1 / 2 < (a : ℝ) + 1 :=
    ⟨⌊t * (n : ℝ) + 1 / 2⌋₊, Nat.floor_le hx0, Nat.lt_floor_add_one _⟩
  have hT : t * (n : ℝ) ≤ 3 / 4 * (n : ℝ) := mul_le_mul_of_nonneg_right h2 hn0.le
  have hlt : (a : ℝ) < (n : ℝ) := by linarith
  have habs : |t * (n : ℝ) - (a : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : t - (a : ℝ) / (n : ℝ) = (t * (n : ℝ) - (a : ℝ)) / (n : ℝ) := by
    first
      | (rw [eq_div_iff hn0.ne', sub_mul, div_mul_cancel₀ _ hn0.ne']; done)
      | (rw [sub_div, mul_div_assoc, div_self hn0.ne', mul_one]; done)
      | (field_simp; done)
  have e2 : (1 : ℝ) / (n : ℝ) / 2 = 1 / 2 / (n : ℝ) := by ring
  refine ⟨a, by exact_mod_cast hlt, ?_⟩
  rw [e, abs_div, abs_of_pos hn0, e2]
  exact div_le_div_of_nonneg_right habs hn0.le

open Classical in
/-- The sites of the annulus of (U10): the grid indices `p` with `4h ≤ ‖gridPt p − z₀‖ < R`,
`h = 1/d`. -/
def annulusSites (d : ℕ) [NeZero d] (R : ℝ) : Finset (ZMod d × ZMod d) :=
  (Finset.univ : Finset (ZMod d × ZMod d)).filter fun p =>
    4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ ‖gridPt p.1 p.2 - zakZeroPt‖ < R

variable {d : ℕ} [NeZero d]

/-- Membership in `annulusSites`. -/
theorem mem_annulusSites {R : ℝ} {p : ZMod d × ZMod d} :
    p ∈ annulusSites d R ↔
      4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ ‖gridPt p.1 p.2 - zakZeroPt‖ < R := by
  unfold annulusSites
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩

/-- The centre `gridPt q r − z₀` of a grid square has real part `(−q).val / d − 1/2`. -/
theorem gridPt_sub_zakZeroPt_re (q r : ZMod d) :
    (gridPt q r - zakZeroPt).re = ((-q).val : ℝ) / (d : ℝ) - 1 / 2 := by
  rw [Complex.sub_re, gridPt_re, zakZeroPt_re]

/-- The centre `gridPt q r − z₀` of a grid square has imaginary part `1/2 − r.val / d`. -/
theorem gridPt_sub_zakZeroPt_im (q r : ZMod d) :
    (gridPt q r - zakZeroPt).im = 1 / 2 - (r.val : ℝ) / (d : ℝ) := by
  rw [Complex.sub_im, gridPt_im, zakZeroPt_im]
  ring

/-- For `3 ≤ d`, every `w` with `‖w‖ ≤ 1/4` lies in the square of some grid point. -/
theorem exists_gridSquare_mem (hd3 : 3 ≤ d) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ∃ p : ZMod d × ZMod d, w ∈ gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)) := by
  obtain ⟨hre1, hre2⟩ := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
  obtain ⟨him1, him2⟩ := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
  obtain ⟨a, ha, hwa⟩ := exists_nat_div_near hd3 (t := w.re + 1 / 2) (by linarith) (by linarith)
  obtain ⟨b, hb, hwb⟩ := exists_nat_div_near hd3 (t := 1 / 2 - w.im) (by linarith) (by linarith)
  obtain ⟨a1, a2⟩ := abs_le.mp hwa
  obtain ⟨b1, b2⟩ := abs_le.mp hwb
  have hre : (gridPt (-(a : ZMod d)) (b : ZMod d) - zakZeroPt).re =
      (a : ℝ) / (d : ℝ) - 1 / 2 := by
    rw [gridPt_sub_zakZeroPt_re, neg_neg, ZMod.val_natCast_of_lt ha]
  have him : (gridPt (-(a : ZMod d)) (b : ZMod d) - zakZeroPt).im =
      1 / 2 - (b : ℝ) / (d : ℝ) := by
    rw [gridPt_sub_zakZeroPt_im, ZMod.val_natCast_of_lt hb]
  refine ⟨(-(a : ZMod d), (b : ZMod d)), ?_⟩
  show w ∈ gridSquare (gridPt (-(a : ZMod d)) (b : ZMod d) - zakZeroPt) (1 / (d : ℝ))
  refine mem_gridSquare.mpr ?_
  try rw [hre, him]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **H16db, inner strip.** For `3 ≤ d` and `R ≤ 1/4`, the annulus `5h ≤ ‖w‖ < R − h` lies in the
union of the squares of the sites `4h ≤ ρ p < R`. -/
theorem annulus_subset_biUnion_gridSquare (hd3 : 3 ≤ d) {R : ℝ} (hR : R ≤ 1 / 4) :
    {w : ℂ | 5 / (d : ℝ) ≤ ‖w‖ ∧ ‖w‖ < R - 1 / (d : ℝ)} ⊆
      ⋃ p ∈ annulusSites d R, gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)) := by
  intro w hw
  have hw' : 5 / (d : ℝ) ≤ ‖w‖ ∧ ‖w‖ < R - 1 / (d : ℝ) := hw
  obtain ⟨h5, hwR⟩ := hw'
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  obtain ⟨p, hp⟩ := exists_gridSquare_mem hd3 (w := w) (by linarith)
  have hball : ‖w - (gridPt p.1 p.2 - zakZeroPt)‖ ≤ 1 / (d : ℝ) :=
    mem_closedBall_iff_norm.mp (gridSquare_subset_closedBall _ _ hp)
  obtain ⟨t1, t2⟩ := abs_le.mp (abs_norm_sub_norm_le w (gridPt p.1 p.2 - zakZeroPt))
  have e5 : 5 / (d : ℝ) = 4 / (d : ℝ) + 1 / (d : ℝ) := by ring
  exact Set.mem_iUnion₂.mpr ⟨p, mem_annulusSites.mpr ⟨by linarith, by linarith⟩, hp⟩

/-- **H16db, outer strip.** The union of the squares of the sites `4h ≤ ρ p < R` lies in the
annulus `3h ≤ ‖w‖ < R + h`. -/
theorem biUnion_gridSquare_subset_annulus (R : ℝ) :
    (⋃ p ∈ annulusSites d R, gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ))) ⊆
      {w : ℂ | 3 / (d : ℝ) ≤ ‖w‖ ∧ ‖w‖ < R + 1 / (d : ℝ)} := by
  intro w hw
  obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨h4, hpR⟩ := mem_annulusSites.mp hp
  have hball : ‖w - (gridPt p.1 p.2 - zakZeroPt)‖ ≤ 1 / (d : ℝ) :=
    mem_closedBall_iff_norm.mp (gridSquare_subset_closedBall _ _ hwp)
  obtain ⟨t1, t2⟩ := abs_le.mp (abs_norm_sub_norm_le w (gridPt p.1 p.2 - zakZeroPt))
  have e4 : 4 / (d : ℝ) = 3 / (d : ℝ) + 1 / (d : ℝ) := by ring
  show 3 / (d : ℝ) ≤ ‖w‖ ∧ ‖w‖ < R + 1 / (d : ℝ)
  exact ⟨by linarith, by linarith⟩

end BLT

end

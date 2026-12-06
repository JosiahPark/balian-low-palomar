module

public import BLTAudit.Basic
public import BLTAudit.VortexGridSum
public import BLTAudit.SingularRiemannSum
public import BLTAudit.VortexEdgeTaylor
public import BLTAudit.VortexShellSums

@[expose] public section

/-!
# H16df. The unmagnetized model sum around the Gaussian Zak zero (§3.2)

Paper §3.2, "the unmagnetized V-edge energy": the two forward edges of the model phase `V` of (U6)
at a site at distance `ρ` from the zero contribute `h² / ρ² + O(h³ / ρ³)` ((U8), (U9)), and the sum
of `h² / ρ²` over the annulus is `2π log (R / (4h)) + O(1)` ((U10)). Here `h = 1/d`, `gridPt` is
the grid point of H16a, `z₀ = zakZeroPt`, `ρ p = ‖gridPt p.1 p.2 − z₀‖`, `annulusSites d R` is the
set of the sites with `4h ≤ ρ p < R` (H16db), and `vortexPhase d q r = ph (gridPt q r − z₀)` is `V`
on the grid (a definition of this file). Proved here, for every `d ≥ 1` (oddness of `d` is not
used):

* `abs_sum_sub_le_of_sites`: the bookkeeping of the sum (site errors `8 c p`, `∑ c ≤ E`, and
  `|∑ t − M| ≤ δ` give `|∑ T − M| ≤ 8 E + δ`);
* `val_add_val_neg`, `val_neg_add_one`: for `q ≠ 0` in `ZMod d`, `q.val + (−q).val = d` and
  `(−(q + 1)).val + 1 = (−q).val`;
* `gridPt_add_one_fst`: `gridPt (q + 1) r = gridPt q r − 1/d` for `q ≠ 0`;
* `gridPt_add_one_snd`: `gridPt q (r + 1) = gridPt q r − (1/d) i` for `r.val + 1 < d`;
* `annulus_site_interior`: for `5 ≤ d` and `ρ ≤ 1/4`: `q ≠ 0`, `q.val + 1 < d` and `r.val + 1 < d`
  (the two forward neighbours of the site meet no seam of the grid);
* `vortex_site_error`: for `5 ≤ d` and `4h ≤ ρ ≤ 1/4`, the two forward edge terms of `vortexPhase`
  at the site differ from `h² / ρ²` by at most `8 h³ / ρ³` (H16dd at the site);
* `vortex_model_sum`: for `6/d ≤ R ≤ 1/4`, the sum over `annulusSites d R` of the two forward edge
  terms of `vortexPhase` is within `150 + 2π log 2` of `2π log (R d / 4)` (`R d / 4 = R / (4h)`):
  `100` from the cubic sum of H16de with `K = d`, and `50 + 2π log 2` from H16dc.

The constant `150 + 2π log 2` is not optimized.

What this file does NOT prove: anything about the magnetic factor `mag d b` on the `q`-edges or the
gauge of `zakExt`, so not the statement `vortex_grid_sum` of H16 (H16dg); the comparison of the
Gaussian phase with `V` in (U7); the core sites `ρ < 4h` and the sites outside the disk. So (3.3),
[HV], [HV₂], [HW], [HU] and Proposition 3.1 (U4) are not proved here, and the file proves nothing
toward [HL], Theorem 4.1 or Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- The model vortex phase `V` of (U6) on the grid: `ph (gridPt q r − z₀)`. -/
def vortexPhase (d : ℕ) (q r : ZMod d) : ℂ := ph (gridPt q r - zakZeroPt)

/-- Bookkeeping: if `|T p − t p| ≤ 8 c p` on `S`, `∑ c ≤ E` and `|∑ t − M| ≤ δ`, then
`|∑ T − M| ≤ B` for every `B ≥ 8 E + δ`. -/
theorem abs_sum_sub_le_of_sites {ι : Type*} (S : Finset ι) (T t c : ι → ℝ) {E M δ B : ℝ}
    (hsite : ∀ p ∈ S, |T p - t p| ≤ 8 * c p) (hc : ∑ p ∈ S, c p ≤ E)
    (hmain : |(∑ p ∈ S, t p) - M| ≤ δ) (hB : 8 * E + δ ≤ B) :
    |(∑ p ∈ S, T p) - M| ≤ B := by
  have h1 : |∑ p ∈ S, (T p - t p)| ≤ ∑ p ∈ S, |T p - t p| := by
    first
      | exact Finset.abs_sum_le_sum_abs _ _
      | simpa only [Real.norm_eq_abs] using norm_sum_le S (fun p => T p - t p)
  have h2 : ∑ p ∈ S, |T p - t p| ≤ ∑ p ∈ S, 8 * c p := Finset.sum_le_sum hsite
  have h3 : (8 : ℝ) * ∑ p ∈ S, c p = ∑ p ∈ S, 8 * c p := by
    first
      | exact Finset.mul_sum _ _ _
      | rw [Finset.mul_sum]
      | simp only [Finset.mul_sum]
  have e : ∑ p ∈ S, (T p - t p) = (∑ p ∈ S, T p) - ∑ p ∈ S, t p := by
    rw [Finset.sum_sub_distrib]
  rw [e] at h1
  obtain ⟨a1, a2⟩ := abs_le.mp (h1.trans h2)
  obtain ⟨b1, b2⟩ := abs_le.mp hmain
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {d : ℕ} [NeZero d]

/-- For `q ≠ 0` in `ZMod d`: `q.val + (−q).val = d`. -/
theorem val_add_val_neg (q : ZMod d) (hq : q ≠ 0) : q.val + (-q).val = d := by
  have ha : q.val < d := ZMod.val_lt q
  have hb : (-q).val < d := ZMod.val_lt (-q)
  have hpos : q.val ≠ 0 := by
    intro h
    first
      | exact hq (ZMod.val_injective d (h.trans ZMod.val_zero.symm))
      | (apply hq; apply ZMod.val_injective d; rw [h, ZMod.val_zero])
  have hz : q + -q = 0 := by ring
  have hv := ZMod.val_add q (-q)
  rw [hz, ZMod.val_zero] at hv
  obtain ⟨k, hk⟩ : ∃ k, q.val + (-q).val = d * k := by
    first
      | exact Nat.dvd_of_mod_eq_zero hv.symm
      | (have hm := Nat.mod_add_div (q.val + (-q).val) d;
         rw [← hv, Nat.zero_add] at hm; exact ⟨_, hm.symm⟩)
  have hk0 : k ≠ 0 := by
    intro h
    subst h
    omega
  have hk2 : k < 2 := by
    by_contra hcon
    have hk' : 2 ≤ k := by omega
    have h2 : d * 2 ≤ d * k := by
      first
        | exact Nat.mul_le_mul_left d hk'
        | exact Nat.mul_le_mul_left hk'
        | exact Nat.mul_le_mul (le_refl d) hk'
    omega
  have hk1 : k = 1 := by omega
  subst hk1
  omega

/-- For `q ≠ 0` in `ZMod d`: `(−(q + 1)).val + 1 = (−q).val`. -/
theorem val_neg_add_one (q : ZMod d) (hq : q ≠ 0) : (-(q + 1)).val + 1 = (-q).val := by
  have hlt : (-(q + 1)).val < d := ZMod.val_lt _
  have hsum : -(q + 1) + 1 = -q := by ring
  by_cases h : (-(q + 1)).val + 1 < d
  · have h1 : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega)
    have hv : (-(q + 1) + 1).val = (-(q + 1)).val + (1 : ZMod d).val :=
      ZMod.val_add_of_lt (by rw [h1]; exact h)
    rw [h1, hsum] at hv
    exact hv.symm
  · exfalso
    have hd : (-(q + 1)).val + 1 = d := by omega
    have e : (((-(q + 1)).val + 1 : ℕ) : ZMod d) = -(q + 1) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hd, hsum] at e
    have h0 : -q = 0 := e.symm.trans (ZMod.natCast_self d)
    exact hq (neg_eq_zero.mp h0)

/-- The forward `q`-neighbour of a grid point: `gridPt (q + 1) r = gridPt q r − 1/d` for
`q ≠ 0`. -/
theorem gridPt_add_one_fst (q r : ZMod d) (hq : q ≠ 0) :
    gridPt (q + 1) r = gridPt q r - ((1 / (d : ℝ) : ℝ) : ℂ) := by
  have hv : ((-q).val : ℝ) = ((-(q + 1)).val : ℝ) + 1 := by
    first
      | exact_mod_cast (val_neg_add_one q hq).symm
      | rw [← val_neg_add_one q hq, Nat.cast_add, Nat.cast_one]
  have e : ((-(q + 1)).val : ℝ) / (d : ℝ) = ((-q).val : ℝ) / (d : ℝ) - 1 / (d : ℝ) := by
    rw [hv]
    ring
  unfold gridPt
  first
    | (rw [e, Complex.ofReal_sub]; ring)
    | (rw [e]; push_cast; ring)
    | (simp only [e, Complex.ofReal_sub]; ring)

/-- The forward `r`-neighbour of a grid point: `gridPt q (r + 1) = gridPt q r − (1/d) i` for
`r.val + 1 < d`. -/
theorem gridPt_add_one_snd (q r : ZMod d) (hr : r.val + 1 < d) :
    gridPt q (r + 1) = gridPt q r - ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
  have h1 : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega)
  have hv : (r + 1).val = r.val + (1 : ZMod d).val := ZMod.val_add_of_lt (by rw [h1]; exact hr)
  rw [h1] at hv
  have e : ((r + 1).val : ℝ) / (d : ℝ) = (r.val : ℝ) / (d : ℝ) + 1 / (d : ℝ) := by
    rw [hv, Nat.cast_add, Nat.cast_one]
    ring
  unfold gridPt
  first
    | (rw [e, Complex.ofReal_add]; ring)
    | (rw [e]; push_cast; ring)
    | (simp only [e, Complex.ofReal_add]; ring)

/-- For `5 ≤ d`, a site within `1/4` of `z₀` and its two forward neighbours meet no seam. -/
theorem annulus_site_interior (hd5 : 5 ≤ d) (q r : ZMod d)
    (h : ‖gridPt q r - zakZeroPt‖ ≤ 1 / 4) : q ≠ 0 ∧ q.val + 1 < d ∧ r.val + 1 < d := by
  have hd5R : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
  obtain ⟨hq, hr⟩ := abs_val_sub_le_of_gridPt q r (by norm_num : (0 : ℝ) ≤ 1 / 4) h
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, neg_zero, ZMod.val_zero, Nat.cast_zero] at hq1
    linarith
  have hsumR : (q.val : ℝ) + ((-q).val : ℝ) = (d : ℝ) := by
    exact_mod_cast val_add_val_neg q hq0
  have hqlt : (q.val : ℝ) + 1 < (d : ℝ) := by linarith
  have hrlt : (r.val : ℝ) + 1 < (d : ℝ) := by linarith
  exact ⟨hq0, by exact_mod_cast hqlt, by exact_mod_cast hrlt⟩

/-- (U8) and (U9) at a site of the grid: for `5 ≤ d` and `4h ≤ ρ ≤ 1/4`, the two forward edge
terms of `vortexPhase` differ from `h² / ρ²` by at most `8 h³ / ρ³`. -/
theorem vortex_site_error (hd5 : 5 ≤ d) (q r : ZMod d)
    (h4 : 4 / (d : ℝ) ≤ ‖gridPt q r - zakZeroPt‖) (h14 : ‖gridPt q r - zakZeroPt‖ ≤ 1 / 4) :
    |‖vortexPhase d q (r + 1) - vortexPhase d q r‖ ^ 2 +
        ‖vortexPhase d (q + 1) r - vortexPhase d q r‖ ^ 2 -
        (1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖ ^ 2| ≤
      8 * ((1 / (d : ℝ)) ^ 3 / ‖gridPt q r - zakZeroPt‖ ^ 3) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  obtain ⟨hq0, -, hr⟩ := annulus_site_interior hd5 q r h14
  have e4 : 4 * (1 / (d : ℝ)) = 4 / (d : ℝ) := by ring
  have hz : 4 * (1 / (d : ℝ)) ≤ ‖gridPt q r - zakZeroPt‖ := by
    rw [e4]
    exact h4
  have key := vortex_edge_pair h1d hz
  have e8 : 8 * (1 / (d : ℝ)) ^ 3 / ‖gridPt q r - zakZeroPt‖ ^ 3 =
      8 * ((1 / (d : ℝ)) ^ 3 / ‖gridPt q r - zakZeroPt‖ ^ 3) := by ring
  have e1 : gridPt (q + 1) r - zakZeroPt =
      gridPt q r - zakZeroPt - ((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [gridPt_add_one_fst q r hq0]
    ring
  have e2 : gridPt q (r + 1) - zakZeroPt =
      gridPt q r - zakZeroPt - ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [gridPt_add_one_snd q r hr]
    ring
  obtain ⟨k1, k2⟩ := abs_le.mp key
  unfold vortexPhase
  rw [e1, e2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **H16df, the unmagnetized model sum.** For `6h ≤ R ≤ 1/4`, `h = 1/d`, the two forward edge
terms of the model phase `V`, summed over the sites `4h ≤ ρ p < R`, are within `150 + 2π log 2` of
`2π log (R / (4h))`. -/
theorem vortex_model_sum {R : ℝ} (hR6 : 6 / (d : ℝ) ≤ R) (hR : R ≤ 1 / 4) :
    |(∑ p ∈ annulusSites d R,
        (‖vortexPhase d p.1 (p.2 + 1) - vortexPhase d p.1 p.2‖ ^ 2 +
          ‖vortexPhase d (p.1 + 1) p.2 - vortexPhase d p.1 p.2‖ ^ 2)) -
        2 * Real.pi * Real.log (R * (d : ℝ) / 4)| ≤ 150 + 2 * Real.pi * Real.log 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h6 : (6 : ℝ) ≤ 1 / 4 * (d : ℝ) := (div_le_iff₀ hd).mp (hR6.trans hR)
  have hd5R : (5 : ℝ) ≤ (d : ℝ) := by linarith
  have hd5 : 5 ≤ d := by exact_mod_cast hd5R
  have hsite : ∀ p ∈ annulusSites d R,
      |(‖vortexPhase d p.1 (p.2 + 1) - vortexPhase d p.1 p.2‖ ^ 2 +
          ‖vortexPhase d (p.1 + 1) p.2 - vortexPhase d p.1 p.2‖ ^ 2) -
          (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2| ≤
        8 * ((1 / (d : ℝ)) ^ 3 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 3) := by
    intro p hp
    obtain ⟨h4, hpR⟩ := mem_annulusSites.mp hp
    exact vortex_site_error hd5 p.1 p.2 h4 (hpR.le.trans hR)
  have hcube := sum_gridPt_annulus_cube_le d (annulusSites d R)
    (annulusSites_dyadic (by linarith : R ≤ 4))
  have hmain := sum_annulusSites_inv_sq hR6 hR
  exact abs_sum_sub_le_of_sites (annulusSites d R)
    (fun p : ZMod d × ZMod d => ‖vortexPhase d p.1 (p.2 + 1) - vortexPhase d p.1 p.2‖ ^ 2 +
      ‖vortexPhase d (p.1 + 1) p.2 - vortexPhase d p.1 p.2‖ ^ 2)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 3 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 3)
    hsite hcube hmain (by linarith)

end BLT

end

module

public import BLTAudit.Basic
public import BLTAudit.LowerBoundZak
public import BLTAudit.VortexCoreSites
public import BLTAudit.ZakEnergySites

@[expose] public section

/-!
# O1. Changing an array at a few sites changes the site sums by at most `24` per site

Notation as in J3: for `ζ : ℤ × ℤ → ℂ` and a site `p` of the `d × d` grid, `siteTerms d ζ p` is the
pair of edge terms of `zakEnergy d ζ` at `p`, which read `ζ` at `(a, b)`, `(a, b + 1)` and `(a + 1, b)`
with `a = p.1.val`, `b = p.2.val`. For arrays `u v : ZMod d → ZMod d → ℂ` this file proves:

* `diffSites u v` (a definition): the sites where `v` and `u` differ, with `mem_diffSites`;
* `touchedSites u v` (a definition): the sites `p`, `(p.1, p.2 − 1)` and `(p.1 − 1, p.2)` for `p` in
  `diffSites u v`, with `card_touchedSites_le` (at most three per changed site);
* `zakExt_eq_of_eq`: `zakExt d v (a, b) = zakExt d u (a, b)` when `v` and `u` agree at the site
  `(a mod d, b mod d)` (the twist factor of H4 does not depend on the array);
* `siteTerms_eq_of_not_mem`: off `touchedSites u v`, the site terms of `zakExt d v` and `zakExt d u`
  are equal;
* `siteTerms_le_eight_of_unit`: for a unit-modulus `v`, every site term of `zakExt d v` is at most `8`
  (`site_terms_le_eight` of I1 with `norm_zakExt` of H4);
* `sum_siteTerms_le_of_diff`: for a unit-modulus `v` and any finite set `S` of sites,
  `∑_{p ∈ S} siteTerms d (zakExt d v) p ≤ ∑_{p ∈ S} siteTerms d (zakExt d u) p + 24 · #(diffSites u v)`.

Nothing is assumed of `u`, and nothing of `d` beyond `d ≠ 0`. This is the perturbation step of the
upper bound for even `d` (O3), where `u` is the Gaussian phase array and `v` the same array with its
zero replaced by `1` (O2).

What this file does NOT prove: any bound on the site sums of a particular array, and so nothing about
(U4), [HU], Theorem 4.1 or Theorem 1.1 of the paper by itself.
-/

noncomputable section

namespace BLT

variable {d : ℕ} [NeZero d]

open Classical in
/-- The sites of the grid where the arrays `v` and `u` differ. -/
def diffSites (u v : ZMod d → ZMod d → ℂ) : Finset (ZMod d × ZMod d) :=
  (Finset.univ : Finset (ZMod d × ZMod d)).filter fun p => v p.1 p.2 ≠ u p.1 p.2

/-- Membership in `diffSites`. -/
theorem mem_diffSites {u v : ZMod d → ZMod d → ℂ} {p : ZMod d × ZMod d} :
    p ∈ diffSites u v ↔ v p.1 p.2 ≠ u p.1 p.2 := by
  unfold diffSites
  first
    | simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    | simp

/-- The sites whose two edge terms read a site where `v` and `u` differ: the changed sites and
their two backward neighbours. -/
def touchedSites (u v : ZMod d → ZMod d → ℂ) : Finset (ZMod d × ZMod d) :=
  diffSites u v ∪ (diffSites u v).image (fun p => (p.1, p.2 - 1)) ∪
    (diffSites u v).image (fun p => (p.1 - 1, p.2))

/-- At most three touched sites per changed site. -/
theorem card_touchedSites_le (u v : ZMod d → ZMod d → ℂ) :
    (touchedSites u v).card ≤ 3 * (diffSites u v).card := by
  unfold touchedSites
  have h1 := Finset.card_union_le (diffSites u v ∪ (diffSites u v).image (fun p => (p.1, p.2 - 1)))
    ((diffSites u v).image (fun p => (p.1 - 1, p.2)))
  have h2 := Finset.card_union_le (diffSites u v) ((diffSites u v).image (fun p => (p.1, p.2 - 1)))
  have h3 : ((diffSites u v).image (fun p => (p.1, p.2 - 1))).card ≤ (diffSites u v).card :=
    Finset.card_image_le
  have h4 : ((diffSites u v).image (fun p => (p.1 - 1, p.2))).card ≤ (diffSites u v).card :=
    Finset.card_image_le
  omega

/-- `((x.val : ℤ) : ZMod d) = x`. -/
theorem intCast_val_zmod (x : ZMod d) : (((x.val : ℕ) : ℤ) : ZMod d) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The continuation of H4 reads the array at one site only. -/
theorem zakExt_eq_of_eq {u v : ZMod d → ZMod d → ℂ} (a b : ℤ)
    (h : v (a : ZMod d) (b : ZMod d) = u (a : ZMod d) (b : ZMod d)) :
    zakExt d v (a, b) = zakExt d u (a, b) := by
  show twistFactor d a (b / (d : ℤ)) * v (a : ZMod d) (b : ZMod d) =
    twistFactor d a (b / (d : ℤ)) * u (a : ZMod d) (b : ZMod d)
  rw [h]

/-- Off the touched sites, the site terms of the two continuations agree. -/
theorem siteTerms_eq_of_not_mem {u v : ZMod d → ZMod d → ℂ} {p : ZMod d × ZMod d}
    (hp : p ∉ touchedSites u v) :
    siteTerms d (zakExt d v) p = siteTerms d (zakExt d u) p := by
  have hmem : ∀ x : ZMod d × ZMod d, v x.1 x.2 ≠ u x.1 x.2 →
      (x = p ∨ (x.1, x.2 - 1) = p ∨ (x.1 - 1, x.2) = p) → False := by
    intro x hx hxp
    apply hp
    unfold touchedSites
    simp only [Finset.mem_union, Finset.mem_image]
    rcases hxp with h | h | h
    · rw [← h]
      exact Or.inl (Or.inl (mem_diffSites.mpr hx))
    · exact Or.inl (Or.inr ⟨x, mem_diffSites.mpr hx, h⟩)
    · exact Or.inr ⟨x, mem_diffSites.mpr hx, h⟩
  have h0 : v p.1 p.2 = u p.1 p.2 := by
    by_contra h
    exact hmem p h (Or.inl rfl)
  have hr : v p.1 (p.2 + 1) = u p.1 (p.2 + 1) := by
    by_contra h
    refine hmem (p.1, p.2 + 1) h (Or.inr (Or.inl ?_))
    first
      | simp
      | exact Prod.ext rfl (add_sub_cancel_right p.2 1)
  have hq : v (p.1 + 1) p.2 = u (p.1 + 1) p.2 := by
    by_contra h
    refine hmem (p.1 + 1, p.2) h (Or.inr (Or.inr ?_))
    first
      | simp
      | exact Prod.ext (add_sub_cancel_right p.1 1) rfl
  have e0 : zakExt d v ((p.1.val : ℤ), (p.2.val : ℤ)) =
      zakExt d u ((p.1.val : ℤ), (p.2.val : ℤ)) := by
    apply zakExt_eq_of_eq
    rw [intCast_val_zmod, intCast_val_zmod]
    exact h0
  have er : zakExt d v ((p.1.val : ℤ), (p.2.val : ℤ) + 1) =
      zakExt d u ((p.1.val : ℤ), (p.2.val : ℤ) + 1) := by
    apply zakExt_eq_of_eq
    rw [Int.cast_add, Int.cast_one, intCast_val_zmod, intCast_val_zmod]
    exact hr
  have eq : zakExt d v ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) =
      zakExt d u ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) := by
    apply zakExt_eq_of_eq
    rw [Int.cast_add, Int.cast_one, intCast_val_zmod, intCast_val_zmod]
    exact hq
  unfold siteTerms
  rw [e0, er, eq]

/-- For a unit-modulus array, each site costs at most `8`. -/
theorem siteTerms_le_eight_of_unit (v : ZMod d → ZMod d → ℂ) (hv : ∀ q r, ‖v q r‖ = 1)
    (p : ZMod d × ZMod d) : siteTerms d (zakExt d v) p ≤ 8 := by
  unfold siteTerms
  exact site_terms_le_eight d (zakExt d v) (norm_zakExt v hv) _ _

/-- **O1.** Replacing `u` by a unit-modulus `v` raises any site sum by at most `24` per changed
site. -/
theorem sum_siteTerms_le_of_diff (u v : ZMod d → ZMod d → ℂ) (hv : ∀ q r, ‖v q r‖ = 1)
    (S : Finset (ZMod d × ZMod d)) :
    ∑ p ∈ S, siteTerms d (zakExt d v) p ≤
      ∑ p ∈ S, siteTerms d (zakExt d u) p + 24 * ((diffSites u v).card : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p ∈ touchedSites u v)
    (siteTerms d (zakExt d v))
  have hin : ∑ p ∈ S.filter (fun p => p ∈ touchedSites u v), siteTerms d (zakExt d v) p ≤
      ∑ p ∈ S.filter (fun p => p ∈ touchedSites u v), (8 : ℝ) :=
    Finset.sum_le_sum fun p _ => siteTerms_le_eight_of_unit v hv p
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

end BLT

end

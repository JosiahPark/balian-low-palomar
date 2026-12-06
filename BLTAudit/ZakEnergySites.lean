module

public import BLTAudit.Basic
public import BLTAudit.ZakEnergyIdentity
public import BLTAudit.GridSquareCover
public import BLTAudit.VortexCoreSites
public import BLTAudit.GaussOuterSum

@[expose] public section

/-!
# J3. The Zak energy as a sum over the sites, and a cover of the sites

Notation as in sections I and J of the roadmap: `h = 1/d`, `z₀ = zakZeroPt`,
`ρ p = ‖gridPt p.1 p.2 − z₀‖`. This file proves:

* `siteTerms d ζ p` (a definition): the two edge terms of `zakEnergy d ζ` at the site `p`,
  `‖ζ (a, b + 1) − ζ (a, b)‖² + ‖mag d b · ζ (a + 1, b) − ζ (a, b)‖²` with `a = p.1.val`,
  `b = p.2.val`, written exactly as in I1, I3, I4, J1 and J2; `siteTerms_nonneg`;
* `zakEnergy_eq_sum_siteTerms`: `zakEnergy d ζ = ∑ p : ZMod d × ZMod d, siteTerms d ζ p`, from
  `sum_sum_zmod_eq_sum_range` (A7c) and `zmod_val_natCast_of_lt` (A7b);
* `sum_siteTerms_le_zakEnergy`: the sum over any finite set of sites is at most `zakEnergy d ζ`;
* `sum_le_add_of_cover`: for `f ≥ 0` on `A ∪ B` and every point of `T` in `A` or in `B`,
  `∑ T f ≤ ∑ A f + ∑ B f`; `sum_union_le_add` (the case `T = A ∪ B`, `f ≥ 0`);
* the finsets `qSeamSites d R` (`R ≤ ρ p`, `p.1 = 0`, `p.2.val + 1 < d`), `rSeamSites d R`
  (`R ≤ ρ p`, `p.1 ≠ 0`, `p.2.val + 1 = d`) and `cornerSites d` (`p.1 = 0`, `p.2.val + 1 = d`),
  their membership lemmas, and `card_cornerSites_le_one`;
* `site_cover`: for every real `R`, every site lies in `coreSites d` (I1), `annulusSites d R`
  (H16db), `outerSites d R` (I4), `qSeamSites d R`, `rSeamSites d R` or `cornerSites d`;
* `zakEnergy_le_cover`: `zakEnergy d ζ` is at most the sum of the six partial sums of `siteTerms`;
* `sum_cornerSites_siteTerms_le`: for a unit-modulus `ζ` the corner costs at most `8`
  (`site_terms_le_eight` of I1).

Unit modulus of `ζ` is used only in the last item, and oddness of `d` nowhere.

What this file does NOT prove: any bound on the six partial sums for the Gaussian phase array
(that is I1, I3, I4, J1, J2), their assembly into the two-sided (3.3) (item J4), and so neither
(U4), [HV₂], [HU], [HL], Theorem 4.1 nor Theorem 1.1 of the paper.
-/

noncomputable section

namespace BLT

/-- The two edge terms of `zakEnergy d ζ` at the site `p`. -/
def siteTerms (d : ℕ) (ζ : ℤ × ℤ → ℂ) (p : ZMod d × ZMod d) : ℝ :=
  ‖ζ ((p.1.val : ℤ), (p.2.val : ℤ) + 1) - ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
    ‖mag d (p.2.val : ℤ) * ζ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
      ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2

open Classical in
/-- The `q`-seam sites: `R ≤ ρ p`, `p.1 = 0` and `p.2.val + 1 < d`. -/
def qSeamSites (d : ℕ) [NeZero d] (R : ℝ) : Finset (ZMod d × ZMod d) :=
  (Finset.univ : Finset (ZMod d × ZMod d)).filter fun p =>
    R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 = 0 ∧ p.2.val + 1 < d

open Classical in
/-- The `r`-seam sites: `R ≤ ρ p`, `p.1 ≠ 0` and `p.2.val + 1 = d`. -/
def rSeamSites (d : ℕ) [NeZero d] (R : ℝ) : Finset (ZMod d × ZMod d) :=
  (Finset.univ : Finset (ZMod d × ZMod d)).filter fun p =>
    R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 ≠ 0 ∧ p.2.val + 1 = d

open Classical in
/-- The corner: `p.1 = 0` and `p.2.val + 1 = d`. -/
def cornerSites (d : ℕ) [NeZero d] : Finset (ZMod d × ZMod d) :=
  (Finset.univ : Finset (ZMod d × ZMod d)).filter fun p => p.1 = 0 ∧ p.2.val + 1 = d

theorem siteTerms_nonneg (d : ℕ) (ζ : ℤ × ℤ → ℂ) (p : ZMod d × ZMod d) :
    0 ≤ siteTerms d ζ p := by
  unfold siteTerms
  positivity

/-- A sum over `T ⊆ A ∪ B` of a function nonnegative on `A ∪ B` is at most `∑ A + ∑ B`. -/
theorem sum_le_add_of_cover {α : Type*} [DecidableEq α] (f : α → ℝ) (T A B : Finset α)
    (hf : ∀ p ∈ A ∪ B, 0 ≤ f p) (hT : ∀ p ∈ T, p ∈ A ∨ p ∈ B) :
    ∑ p ∈ T, f p ≤ ∑ p ∈ A, f p + ∑ p ∈ B, f p := by
  have hsub : T ⊆ A ∪ B := fun p hp => Finset.mem_union.mpr (hT p hp)
  have h1 : ∑ p ∈ T, f p ≤ ∑ p ∈ A ∪ B, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hf p hp
  have h2 : ∑ p ∈ A ∪ B, f p + ∑ p ∈ A ∩ B, f p = ∑ p ∈ A, f p + ∑ p ∈ B, f p :=
    Finset.sum_union_inter
  have h3 : 0 ≤ ∑ p ∈ A ∩ B, f p :=
    Finset.sum_nonneg fun p hp =>
      hf p (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hp).1))
  linarith

/-- For `f ≥ 0`, `∑ (A ∪ B) f ≤ ∑ A f + ∑ B f`. -/
theorem sum_union_le_add {α : Type*} [DecidableEq α] (f : α → ℝ) (hf : ∀ p, 0 ≤ f p)
    (A B : Finset α) : ∑ p ∈ A ∪ B, f p ≤ ∑ p ∈ A, f p + ∑ p ∈ B, f p :=
  sum_le_add_of_cover f (A ∪ B) A B (fun p _ => hf p) fun p hp => Finset.mem_union.mp hp

variable {d : ℕ} [NeZero d]

/-- **J3.** The Zak energy is the sum of the two edge terms over the `d²` sites. -/
theorem zakEnergy_eq_sum_siteTerms (ζ : ℤ × ℤ → ℂ) :
    zakEnergy d ζ = ∑ p : ZMod d × ZMod d, siteTerms d ζ p := by
  have hp : ∑ p : ZMod d × ZMod d, siteTerms d ζ p =
      ∑ q : ZMod d, ∑ r : ZMod d, siteTerms d ζ (q, r) := by
    first
      | exact Fintype.sum_prod_type _
      | exact Fintype.sum_prod_type
      | rw [← Finset.univ_product_univ, Finset.sum_product]
  have h : ∑ q : ZMod d, ∑ r : ZMod d, siteTerms d ζ (q, r) =
      ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d, siteTerms d ζ ((q : ZMod d), (r : ZMod d)) :=
    sum_sum_zmod_eq_sum_range fun q r => siteTerms d ζ (q, r)
  rw [hp, h]
  unfold zakEnergy
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => ?_
  have hq' : ((q : ZMod d)).val = q := zmod_val_natCast_of_lt (Finset.mem_range.mp hq)
  have hr' : ((r : ZMod d)).val = r := zmod_val_natCast_of_lt (Finset.mem_range.mp hr)
  simp only [siteTerms, hq', hr']

/-- The sum of the site terms over any finite set of sites is at most the Zak energy. -/
theorem sum_siteTerms_le_zakEnergy (ζ : ℤ × ℤ → ℂ) (S : Finset (ZMod d × ZMod d)) :
    ∑ p ∈ S, siteTerms d ζ p ≤ zakEnergy d ζ := by
  rw [zakEnergy_eq_sum_siteTerms]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun p _ _ => siteTerms_nonneg d ζ p

theorem mem_qSeamSites {R : ℝ} {p : ZMod d × ZMod d} :
    p ∈ qSeamSites d R ↔ R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 = 0 ∧ p.2.val + 1 < d := by
  unfold qSeamSites
  first
    | exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    | simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_rSeamSites {R : ℝ} {p : ZMod d × ZMod d} :
    p ∈ rSeamSites d R ↔ R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 ≠ 0 ∧ p.2.val + 1 = d := by
  unfold rSeamSites
  first
    | exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    | simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_cornerSites {p : ZMod d × ZMod d} :
    p ∈ cornerSites d ↔ p.1 = 0 ∧ p.2.val + 1 = d := by
  unfold cornerSites
  first
    | exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    | simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- There is at most one corner site. -/
theorem card_cornerSites_le_one : (cornerSites d).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨ha1, ha2⟩ := mem_cornerSites.mp ha
  obtain ⟨hb1, hb2⟩ := mem_cornerSites.mp hb
  have h1 : a.1 = b.1 := ha1.trans hb1.symm
  have hv : a.2.val = b.2.val := by omega
  have h2 : a.2 = b.2 := by
    first
      | exact ZMod.val_injective d hv
      | exact ZMod.val_injective hv
  first
    | exact Prod.ext h1 h2
    | exact Prod.ext_iff.mpr ⟨h1, h2⟩

/-- **J3, the cover.** Every site is a core, annulus, outer, `q`-seam, `r`-seam or corner site. -/
theorem site_cover (R : ℝ) (p : ZMod d × ZMod d) :
    p ∈ coreSites d ∨ p ∈ annulusSites d R ∨ p ∈ outerSites d R ∨ p ∈ qSeamSites d R ∨
      p ∈ rSeamSites d R ∨ p ∈ cornerSites d := by
  have hlt : p.2.val < d := ZMod.val_lt p.2
  by_cases hc : ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 4 / (d : ℝ)
  · exact Or.inl (mem_coreSites.mpr hc)
  have hc' : 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ := (not_le.mp hc).le
  by_cases ha : ‖gridPt p.1 p.2 - zakZeroPt‖ < R
  · exact Or.inr (Or.inl (mem_annulusSites.mpr ⟨hc', ha⟩))
  have ha' : R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ := not_lt.mp ha
  by_cases hq : p.1 = 0
  · by_cases hr : p.2.val + 1 < d
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_qSeamSites.mpr ⟨ha', hq, hr⟩))))
    · have hr' : p.2.val + 1 = d := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_cornerSites.mpr ⟨hq, hr'⟩)))))
  · by_cases hr : p.2.val + 1 < d
    · exact Or.inr (Or.inr (Or.inl (mem_outerSites.mpr ⟨ha', hq, hr⟩)))
    · have hr' : p.2.val + 1 = d := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_rSeamSites.mpr ⟨ha', hq, hr'⟩)))))

/-- The Zak energy is at most the sum of the site terms over the six sets of `site_cover`. -/
theorem zakEnergy_le_cover (ζ : ℤ × ℤ → ℂ) (R : ℝ) :
    zakEnergy d ζ ≤
      ∑ p ∈ coreSites d, siteTerms d ζ p + ∑ p ∈ annulusSites d R, siteTerms d ζ p +
        ∑ p ∈ outerSites d R, siteTerms d ζ p + ∑ p ∈ qSeamSites d R, siteTerms d ζ p +
          ∑ p ∈ rSeamSites d R, siteTerms d ζ p + ∑ p ∈ cornerSites d, siteTerms d ζ p := by
  have hf : ∀ p, 0 ≤ siteTerms d ζ p := siteTerms_nonneg d ζ
  have hU : (Finset.univ : Finset (ZMod d × ZMod d)) ⊆ coreSites d ∪ annulusSites d R ∪
      outerSites d R ∪ qSeamSites d R ∪ rSeamSites d R ∪ cornerSites d := by
    intro p _
    simp only [Finset.mem_union]
    rcases site_cover R p with h | h | h | h | h | h <;> tauto
  have h0 : ∑ p, siteTerms d ζ p ≤ ∑ p ∈ coreSites d ∪ annulusSites d R ∪
      outerSites d R ∪ qSeamSites d R ∪ rSeamSites d R ∪ cornerSites d, siteTerms d ζ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hU fun p _ _ => hf p
  have h1 := sum_union_le_add (siteTerms d ζ) hf (coreSites d ∪ annulusSites d R ∪
    outerSites d R ∪ qSeamSites d R ∪ rSeamSites d R) (cornerSites d)
  have h2 := sum_union_le_add (siteTerms d ζ) hf (coreSites d ∪ annulusSites d R ∪
    outerSites d R ∪ qSeamSites d R) (rSeamSites d R)
  have h3 := sum_union_le_add (siteTerms d ζ) hf (coreSites d ∪ annulusSites d R ∪
    outerSites d R) (qSeamSites d R)
  have h4 := sum_union_le_add (siteTerms d ζ) hf (coreSites d ∪ annulusSites d R)
    (outerSites d R)
  have h5 := sum_union_le_add (siteTerms d ζ) hf (coreSites d) (annulusSites d R)
  rw [zakEnergy_eq_sum_siteTerms]
  linarith

/-- For a unit-modulus array the corner costs at most `8`. -/
theorem sum_cornerSites_siteTerms_le (ζ : ℤ × ℤ → ℂ) (hζ : ∀ p, ‖ζ p‖ = 1) :
    ∑ p ∈ cornerSites d, siteTerms d ζ p ≤ 8 := by
  have h1 : ∑ p ∈ cornerSites d, siteTerms d ζ p ≤ ∑ p ∈ cornerSites d, (8 : ℝ) :=
    Finset.sum_le_sum fun p _ => site_terms_le_eight d ζ hζ (p.1.val : ℤ) (p.2.val : ℤ)
  have h2 : ∑ p ∈ cornerSites d, (8 : ℝ) = ((cornerSites d).card : ℝ) * 8 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((cornerSites d).card : ℝ) ≤ 1 := by exact_mod_cast card_cornerSites_le_one
  linarith

end BLT

end

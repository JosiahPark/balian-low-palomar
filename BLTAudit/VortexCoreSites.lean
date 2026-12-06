module

public import BLTAudit.Basic
public import BLTAudit.EdgeEnergy
public import BLTAudit.VortexGridSum

@[expose] public section

/-!
# I1. The core sites around the Gaussian Zak zero cost `O(1)` (§3.2)

Paper §3.2, in the proof of (U4): "There are only `O(1)` sites with `r_{m,n} < 4h`, and each squared
edge of unit phases is at most `4`; these core edges therefore cost `O(1)`." Here `h = 1/d`,
`gridPt` is the grid point of H16a, `z₀ = zakZeroPt`, `ρ p = ‖gridPt p.1 p.2 − z₀‖`, and the two edge
terms of `zakEnergy d ζ` at a site `p` are
`‖ζ (a, b + 1) − ζ (a, b)‖ ^ 2 + ‖mag d b * ζ (a + 1, b) − ζ (a, b)‖ ^ 2` with `a = (p.1.val : ℤ)` and
`b = (p.2.val : ℤ)` (the summand of `zakEnergy` at `q = p.1.val`, `r = p.2.val`). Proved here, for
every `d ≥ 1` (oddness of `d` is not used) and every unit-modulus `ζ : ℤ × ℤ → ℂ` (no gluing is
needed):

* `sq_norm_sub_le_four`: `‖x − y‖ ^ 2 ≤ 4` for `‖x‖ ≤ 1` and `‖y‖ ≤ 1`;
* `site_terms_le_eight`: the two edge terms at any site are at most `8` (with `norm_mag` of B1);
* `coreSites d`: the finset of the sites with `ρ p ≤ 4/d` (a definition, with `mem_coreSites`);
* `sum_site_terms_le_of_core`: over any finite set of sites with `ρ p ≤ 4/d`, the two edge terms
  total at most `648 = 81 · 8` (`card_gridPt_core_le` of H16a: at most `81` such sites);
* `core_sites_sum_le`: the same over `coreSites d`.

The core is taken closed, `ρ p ≤ 4/d`, so it contains the paper's sites `ρ < 4h`; together with
`annulusSites d R` of H16db (`4h ≤ ρ < R`) it covers every site with `ρ < R`.

What this file does NOT prove: anything about the sites with `ρ ≥ 4h`, the Gaussian phase in
particular (I3, I4), or the seam edges; so (U4), (3.3), [HV₂], [HV], [HU] and Proposition 3.1 are not
proved here, and the file proves nothing toward [HL], Theorem 4.1 or Theorem 1.1: H3 and H14 keep
these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- Two complex numbers of norm at most `1` are at squared distance at most `4`. -/
theorem sq_norm_sub_le_four (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ^ 2 ≤ 4 := by
  have h : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
  have h0 := norm_nonneg (x - y)
  nlinarith

/-- The two edge terms of `zakEnergy d ζ` at one site are at most `8` for a unit-modulus `ζ`. -/
theorem site_terms_le_eight (d : ℕ) (ζ : ℤ × ℤ → ℂ) (hζ : ∀ p, ‖ζ p‖ = 1) (a b : ℤ) :
    ‖ζ (a, b + 1) - ζ (a, b)‖ ^ 2 + ‖mag d b * ζ (a + 1, b) - ζ (a, b)‖ ^ 2 ≤ 8 := by
  have h1 : ‖ζ (a, b + 1) - ζ (a, b)‖ ^ 2 ≤ 4 :=
    sq_norm_sub_le_four _ _ (hζ _).le (hζ _).le
  have hm : ‖mag d b * ζ (a + 1, b)‖ = 1 := by
    rw [norm_mul, norm_mag, hζ, one_mul]
  have h2 : ‖mag d b * ζ (a + 1, b) - ζ (a, b)‖ ^ 2 ≤ 4 :=
    sq_norm_sub_le_four _ _ hm.le (hζ _).le
  linarith

variable {d : ℕ} [NeZero d]

open Classical in
/-- The core sites: the grid indices `p` with `‖gridPt p − z₀‖ ≤ 4h`, `h = 1/d`. -/
def coreSites (d : ℕ) [NeZero d] : Finset (ZMod d × ZMod d) :=
  (Finset.univ : Finset (ZMod d × ZMod d)).filter fun p =>
    ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 4 / (d : ℝ)

/-- Membership in `coreSites`. -/
theorem mem_coreSites {p : ZMod d × ZMod d} :
    p ∈ coreSites d ↔ ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 4 / (d : ℝ) := by
  unfold coreSites
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩

/-- Over any finite set of sites within `4h` of `z₀`, the two edge terms of a unit-modulus array
total at most `648`. -/
theorem sum_site_terms_le_of_core (ζ : ℤ × ℤ → ℂ) (hζ : ∀ p, ‖ζ p‖ = 1)
    (S : Finset (ZMod d × ZMod d))
    (hS : ∀ p ∈ S, ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 4 / (d : ℝ)) :
    ∑ p ∈ S, (‖ζ ((p.1.val : ℤ), (p.2.val : ℤ) + 1) - ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
        ‖mag d (p.2.val : ℤ) * ζ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
          ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) ≤ 648 := by
  have h1 : ∑ p ∈ S, (‖ζ ((p.1.val : ℤ), (p.2.val : ℤ) + 1) - ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
        ‖mag d (p.2.val : ℤ) * ζ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
          ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) ≤ ∑ p ∈ S, (8 : ℝ) :=
    Finset.sum_le_sum fun p _ => site_terms_le_eight d ζ hζ _ _
  have h2 : ∑ p ∈ S, (8 : ℝ) = (S.card : ℝ) * 8 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (S.card : ℝ) ≤ 81 := card_gridPt_core_le S hS
  linarith

/-- **I1.** The core sites cost at most `648`, for every unit-modulus array. -/
theorem core_sites_sum_le (ζ : ℤ × ℤ → ℂ) (hζ : ∀ p, ‖ζ p‖ = 1) :
    ∑ p ∈ coreSites d,
      (‖ζ ((p.1.val : ℤ), (p.2.val : ℤ) + 1) - ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
        ‖mag d (p.2.val : ℤ) * ζ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
          ζ ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) ≤ 648 :=
  sum_site_terms_le_of_core ζ hζ (coreSites d) fun _ hp => mem_coreSites.mp hp

end BLT

end

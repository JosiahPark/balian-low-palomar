module

public import BLTAudit.DefectCount
public import BLTAudit.EdgePeriodicity
public import BLTAudit.TotalCharge

@[expose] public section

/-!
# M1. Bad plaquettes (§4.1, (L5); roadmap section M, the vortex lower bound [HLζ])

For an array `ζ : ℤ × ℤ → ℂ` and a threshold `η`, the plaquette with lower left corner `(q, r)`
is *bad* (`IsBadPlaq d ζ η q r`) if one of its four edges is large, i.e. one of
`|aQ d ζ q r|`, `|aQ d ζ q (r + 1)|`, `|aR ζ q r|`, `|aR ζ (q + 1) r|` is at least `η`.
`badPlaquettes d ζ η` is the finite set of bad plaquettes `(q, r)` of the `d × d` square,
`q r < d`. This file proves:

* `isBadPlaq_of_large_aQ`, `isBadPlaq_of_large_aR`: a large edge makes both plaquettes on its two
  sides bad;
* `isBadPlaq_add_period_q`, `isBadPlaq_add_period_r`: badness is `d`-periodic in each index for a
  twisted array (from the periodicity of the edge numbers, B2a);
* `mem_badPlaquettes_iff`: membership for reduced indices;
* `plaquetteCharge_eq_zero_of_not_bad`: a plaquette that is not bad is neutral, by (L3) with four
  small edges (`plaquetteCharge_eq_zero_of_small` of B4);
* `card_badPlaquettes_le`: `#bad ≤ 2 (#largeEdgesR + #largeEdgesQ)`, the second inequality of
  (L5): every bad plaquette of the square is one of the at most two plaquettes bordering a large
  edge of the square (after reducing the position of the edge mod `d`, using periodicity);
* `badPlaquettes_nonempty`: for a twisted array with `0 < d` and `4η + 2π/d² < 2π` there is a bad
  plaquette, since otherwise every plaquette would be neutral, against total charge one (L4).

Helpers (prefix `badPlaq_`): `badPlaq_prev` (the previous index mod `d`), the incidence maps
`badPlaq_incR`, `badPlaq_incQ` (the two plaquettes bordering an `r`-edge, resp. a `q`-edge), their
cardinality and membership lemmas, and the four membership lemmas `badPlaq_mem_unionQ_self`,
`badPlaq_mem_unionQ_up`, `badPlaq_mem_unionR_self`, `badPlaq_mem_unionR_up` behind
`badPlaq_subset_union`.

Not proved here: the bound `#large edges ≲ log d / η²` (that is `four_mul_card_large_edges_le` of
G2) and its combination (L14) with the count of this file (item M2); the ball growth of §4.3, the
test function and the duality argument of section M. It proves nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

open Finset

namespace BLT

/-- Plaquette `(q, r)` is bad if one of its four edges is large. -/
def IsBadPlaq (d : ℕ) (ζ : ℤ × ℤ → ℂ) (η : ℝ) (q r : ℤ) : Prop :=
  η ≤ |aQ d ζ q r| ∨ η ≤ |aQ d ζ q (r + 1)| ∨ η ≤ |aR ζ q r| ∨ η ≤ |aR ζ (q + 1) r|

/-- The bad plaquettes of the `d × d` square. -/
noncomputable def badPlaquettes (d : ℕ) (ζ : ℤ × ℤ → ℂ) (η : ℝ) : Finset (ℕ × ℕ) := by
  classical exact (Finset.range d ×ˢ Finset.range d).filter fun p => IsBadPlaq d ζ η (p.1 : ℤ) (p.2 : ℤ)

/-- A large `q`-edge at `(q, r)` makes the plaquettes `(q, r)` and `(q, r - 1)` bad. -/
theorem isBadPlaq_of_large_aQ {d : ℕ} {ζ : ℤ × ℤ → ℂ} {η : ℝ} {q r : ℤ} (h : η ≤ |aQ d ζ q r|) :
    IsBadPlaq d ζ η q r ∧ IsBadPlaq d ζ η q (r - 1) := by
  have e : r - 1 + 1 = r := by ring
  refine ⟨?_, ?_⟩
  · unfold IsBadPlaq
    exact Or.inl h
  · unfold IsBadPlaq
    rw [e]
    exact Or.inr (Or.inl h)

/-- A large `r`-edge at `(q, r)` makes the plaquettes `(q, r)` and `(q - 1, r)` bad. -/
theorem isBadPlaq_of_large_aR {d : ℕ} {ζ : ℤ × ℤ → ℂ} {η : ℝ} {q r : ℤ} (h : η ≤ |aR ζ q r|) :
    IsBadPlaq d ζ η q r ∧ IsBadPlaq d ζ η (q - 1) r := by
  have e : q - 1 + 1 = q := by ring
  refine ⟨?_, ?_⟩
  · unfold IsBadPlaq
    exact Or.inr (Or.inr (Or.inl h))
  · unfold IsBadPlaq
    rw [e]
    exact Or.inr (Or.inr (Or.inr h))

/-- Periodicity of badness (twisted arrays): one period in `q`. -/
theorem isBadPlaq_add_period_q {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) (η : ℝ)
    (q r : ℤ) : IsBadPlaq d ζ η (q + d) r ↔ IsBadPlaq d ζ η q r := by
  have e : q + (d : ℤ) + 1 = q + 1 + (d : ℤ) := by ring
  unfold IsBadPlaq
  rw [e, aQ_add_period_q h q r, aQ_add_period_q h q (r + 1), aR_add_period_q h q r,
    aR_add_period_q h (q + 1) r]

/-- Periodicity of badness (twisted arrays): one period in `r`. -/
theorem isBadPlaq_add_period_r {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) (η : ℝ)
    (q r : ℤ) : IsBadPlaq d ζ η q (r + d) ↔ IsBadPlaq d ζ η q r := by
  have e : r + (d : ℤ) + 1 = r + 1 + (d : ℤ) := by ring
  unfold IsBadPlaq
  rw [e, aQ_add_period_r h hd q r, aQ_add_period_r h hd q (r + 1), aR_add_period_r h q r,
    aR_add_period_r h (q + 1) r]

/-- Membership for reduced indices. -/
theorem mem_badPlaquettes_iff {d : ℕ} {ζ : ℤ × ℤ → ℂ} {η : ℝ} {p : ℕ × ℕ} :
    p ∈ badPlaquettes d ζ η ↔ p.1 < d ∧ p.2 < d ∧ IsBadPlaq d ζ η (p.1 : ℤ) (p.2 : ℤ) := by
  classical
  unfold badPlaquettes
  constructor
  · intro hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_product.mp h1.1
    exact ⟨Finset.mem_range.mp h2.1, Finset.mem_range.mp h2.2, h1.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩, h3⟩

/-- Neutrality of the other plaquettes ((L3) with four small edges). -/
theorem plaquetteCharge_eq_zero_of_not_bad {d : ℕ} {ζ : ℤ × ℤ → ℂ} (hζ : ∀ p, ‖ζ p‖ = 1) {η : ℝ}
    (hη : 4 * η + 2 * Real.pi / (d : ℝ) ^ 2 < 2 * Real.pi) {q r : ℤ} (h : ¬ IsBadPlaq d ζ η q r) :
    plaquetteCharge d ζ q r = 0 := by
  unfold IsBadPlaq at h
  have h1 : |aQ d ζ q r| < η :=
    not_le.mp fun hc : η ≤ |aQ d ζ q r| => h (Or.inl hc)
  have h3 : |aQ d ζ q (r + 1)| < η :=
    not_le.mp fun hc : η ≤ |aQ d ζ q (r + 1)| => h (Or.inr (Or.inl hc))
  have h4 : |aR ζ q r| < η :=
    not_le.mp fun hc : η ≤ |aR ζ q r| => h (Or.inr (Or.inr (Or.inl hc)))
  have h2 : |aR ζ (q + 1) r| < η :=
    not_le.mp fun hc : η ≤ |aR ζ (q + 1) r| => h (Or.inr (Or.inr (Or.inr hc)))
  exact plaquetteCharge_eq_zero_of_small d ζ hζ q r hη h1 h2 h3 h4

/-! ### Counting bad plaquettes against large edges -/

/-- The previous index mod `d` of `k < d`: `d - 1` for `k = 0`, else `k - 1`. -/
def badPlaq_prev (d k : ℕ) : ℕ := if k = 0 then d - 1 else k - 1

/-- The (at most two) plaquettes bordering the `r`-edge at position `e = (q, r)`:
`(q, r)` and `(q - 1 mod d, r)`. -/
def badPlaq_incR (d : ℕ) (e : ℕ × ℕ) : Finset (ℕ × ℕ) := {e, (badPlaq_prev d e.1, e.2)}

/-- The (at most two) plaquettes bordering the `q`-edge at position `e = (q, r)`:
`(q, r)` and `(q, r - 1 mod d)`. -/
def badPlaq_incQ (d : ℕ) (e : ℕ × ℕ) : Finset (ℕ × ℕ) := {e, (e.1, badPlaq_prev d e.2)}

/-- An `r`-edge borders at most two plaquettes. -/
theorem badPlaq_card_incR_le (d : ℕ) (e : ℕ × ℕ) : (badPlaq_incR d e).card ≤ 2 := by
  unfold badPlaq_incR
  exact Finset.card_le_two

/-- A `q`-edge borders at most two plaquettes. -/
theorem badPlaq_card_incQ_le (d : ℕ) (e : ℕ × ℕ) : (badPlaq_incQ d e).card ≤ 2 := by
  unfold badPlaq_incQ
  exact Finset.card_le_two

/-- The `r`-edge at `e` borders the plaquette `e`. -/
theorem badPlaq_mem_incR_self (d : ℕ) (e : ℕ × ℕ) : e ∈ badPlaq_incR d e := by
  unfold badPlaq_incR
  exact Finset.mem_insert_self _ _

/-- The `r`-edge at `(q, r)` borders the plaquette `(q - 1 mod d, r)`. -/
theorem badPlaq_mem_incR_prev (d q r : ℕ) : (badPlaq_prev d q, r) ∈ badPlaq_incR d (q, r) := by
  unfold badPlaq_incR
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The `q`-edge at `e` borders the plaquette `e`. -/
theorem badPlaq_mem_incQ_self (d : ℕ) (e : ℕ × ℕ) : e ∈ badPlaq_incQ d e := by
  unfold badPlaq_incQ
  exact Finset.mem_insert_self _ _

/-- The `q`-edge at `(q, r)` borders the plaquette `(q, r - 1 mod d)`. -/
theorem badPlaq_mem_incQ_prev (d q r : ℕ) : (q, badPlaq_prev d r) ∈ badPlaq_incQ d (q, r) := by
  unfold badPlaq_incQ
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- `badPlaq_prev d (k + 1) = k`. -/
theorem badPlaq_prev_succ (d k : ℕ) : badPlaq_prev d (k + 1) = k := by
  first
    | (unfold badPlaq_prev; split_ifs with h0 <;> omega)
    | (rw [badPlaq_prev, if_neg (by omega)]; omega)
    | simp [badPlaq_prev]

/-- `badPlaq_prev d 0 = d - 1`, written as `k` with `k + 1 = d`. -/
theorem badPlaq_prev_zero {d k : ℕ} (hk : k + 1 = d) : badPlaq_prev d 0 = k := by
  first
    | (unfold badPlaq_prev; split_ifs with h0 <;> omega)
    | (rw [badPlaq_prev, if_pos rfl]; omega)
    | (simp only [badPlaq_prev, if_pos]; omega)

/-- Membership in `largeEdgesR` for reduced indices. -/
theorem badPlaq_mem_largeEdgesR {d : ℕ} {ζ : ℤ × ℤ → ℂ} {η : ℝ} {q r : ℕ} (hq : q < d)
    (hr : r < d) (h : η ≤ |aR ζ (q : ℤ) (r : ℤ)|) : (q, r) ∈ largeEdgesR d ζ η := by
  unfold largeEdgesR
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr hr⟩, h⟩

/-- Membership in `largeEdgesQ` for reduced indices. -/
theorem badPlaq_mem_largeEdgesQ {d : ℕ} {ζ : ℤ × ℤ → ℂ} {η : ℝ} {q r : ℕ} (hq : q < d)
    (hr : r < d) (h : η ≤ |aQ d ζ (q : ℤ) (r : ℤ)|) : (q, r) ∈ largeEdgesQ d ζ η := by
  unfold largeEdgesQ
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr hr⟩, h⟩

/-- A large `q`-edge at `(q, r)` (the lower edge) puts `(q, r)` in the `q`-edge union. -/
theorem badPlaq_mem_unionQ_self {d : ℕ} {ζ : ℤ × ℤ → ℂ} {η : ℝ} {q r : ℕ} (hq : q < d)
    (hr : r < d) (hb : η ≤ |aQ d ζ (q : ℤ) (r : ℤ)|) :
    (q, r) ∈ (largeEdgesQ d ζ η).biUnion (badPlaq_incQ d) :=
  Finset.mem_biUnion.mpr ⟨(q, r), badPlaq_mem_largeEdgesQ hq hr hb, badPlaq_mem_incQ_self d (q, r)⟩

/-- A large `q`-edge at `(q, r + 1)` (the upper edge) puts `(q, r)` in the `q`-edge union. -/
theorem badPlaq_mem_unionQ_up {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) {η : ℝ}
    {q r : ℕ} (hq : q < d) (hr : r < d) (hb : η ≤ |aQ d ζ (q : ℤ) ((r : ℤ) + 1)|) :
    (q, r) ∈ (largeEdgesQ d ζ η).biUnion (badPlaq_incQ d) := by
  rcases Nat.lt_or_ge (r + 1) d with hlt | hge
  · have hc : (((r + 1 : ℕ) : ℤ)) = (r : ℤ) + 1 := by
      first | omega | (push_cast; ring) | exact Nat.cast_succ r
    have hb' : η ≤ |aQ d ζ (q : ℤ) ((r + 1 : ℕ) : ℤ)| := by
      rw [hc]
      exact hb
    have hm : (q, badPlaq_prev d (r + 1)) ∈ badPlaq_incQ d (q, r + 1) :=
      badPlaq_mem_incQ_prev d q (r + 1)
    rw [badPlaq_prev_succ d r] at hm
    exact Finset.mem_biUnion.mpr ⟨(q, r + 1), badPlaq_mem_largeEdgesQ hq hlt hb', hm⟩
  · have hr1 : r + 1 = d := by omega
    have hc : (r : ℤ) + 1 = 0 + (d : ℤ) := by omega
    have hb0 : η ≤ |aQ d ζ (q : ℤ) 0| := by
      rw [hc, aQ_add_period_r h hd (q : ℤ) 0] at hb
      exact hb
    have hb' : η ≤ |aQ d ζ (q : ℤ) ((0 : ℕ) : ℤ)| := by
      first | (rw [Nat.cast_zero]; exact hb0) | exact_mod_cast hb0 | exact hb0
    have hm : (q, badPlaq_prev d 0) ∈ badPlaq_incQ d (q, 0) := badPlaq_mem_incQ_prev d q 0
    rw [badPlaq_prev_zero hr1] at hm
    exact Finset.mem_biUnion.mpr ⟨(q, 0), badPlaq_mem_largeEdgesQ hq hd hb', hm⟩

/-- A large `r`-edge at `(q, r)` (the left edge) puts `(q, r)` in the `r`-edge union. -/
theorem badPlaq_mem_unionR_self {d : ℕ} {ζ : ℤ × ℤ → ℂ} {η : ℝ} {q r : ℕ} (hq : q < d)
    (hr : r < d) (hb : η ≤ |aR ζ (q : ℤ) (r : ℤ)|) :
    (q, r) ∈ (largeEdgesR d ζ η).biUnion (badPlaq_incR d) :=
  Finset.mem_biUnion.mpr ⟨(q, r), badPlaq_mem_largeEdgesR hq hr hb, badPlaq_mem_incR_self d (q, r)⟩

/-- A large `r`-edge at `(q + 1, r)` (the right edge) puts `(q, r)` in the `r`-edge union. -/
theorem badPlaq_mem_unionR_up {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) {η : ℝ}
    {q r : ℕ} (hq : q < d) (hr : r < d) (hb : η ≤ |aR ζ ((q : ℤ) + 1) (r : ℤ)|) :
    (q, r) ∈ (largeEdgesR d ζ η).biUnion (badPlaq_incR d) := by
  rcases Nat.lt_or_ge (q + 1) d with hlt | hge
  · have hc : (((q + 1 : ℕ) : ℤ)) = (q : ℤ) + 1 := by
      first | omega | (push_cast; ring) | exact Nat.cast_succ q
    have hb' : η ≤ |aR ζ ((q + 1 : ℕ) : ℤ) (r : ℤ)| := by
      rw [hc]
      exact hb
    have hm : (badPlaq_prev d (q + 1), r) ∈ badPlaq_incR d (q + 1, r) :=
      badPlaq_mem_incR_prev d (q + 1) r
    rw [badPlaq_prev_succ d q] at hm
    exact Finset.mem_biUnion.mpr ⟨(q + 1, r), badPlaq_mem_largeEdgesR hlt hr hb', hm⟩
  · have hq1 : q + 1 = d := by omega
    have hc : (q : ℤ) + 1 = 0 + (d : ℤ) := by omega
    have hb0 : η ≤ |aR ζ 0 (r : ℤ)| := by
      rw [hc, aR_add_period_q h 0 (r : ℤ)] at hb
      exact hb
    have hb' : η ≤ |aR ζ ((0 : ℕ) : ℤ) (r : ℤ)| := by
      first | (rw [Nat.cast_zero]; exact hb0) | exact_mod_cast hb0 | exact hb0
    have hm : (badPlaq_prev d 0, r) ∈ badPlaq_incR d (0, r) := badPlaq_mem_incR_prev d 0 r
    rw [badPlaq_prev_zero hq1] at hm
    exact Finset.mem_biUnion.mpr ⟨(0, r), badPlaq_mem_largeEdgesR hd hr hb', hm⟩

/-- Every bad plaquette of the square borders a large edge of the square. -/
theorem badPlaq_subset_union {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) (η : ℝ) :
    badPlaquettes d ζ η ⊆
      (largeEdgesR d ζ η).biUnion (badPlaq_incR d) ∪ (largeEdgesQ d ζ η).biUnion (badPlaq_incQ d) := by
  intro p hp
  obtain ⟨q, r⟩ := p
  have hmem := mem_badPlaquettes_iff.mp hp
  have hq : q < d := hmem.1
  have hr : r < d := hmem.2.1
  have hb : IsBadPlaq d ζ η (q : ℤ) (r : ℤ) := hmem.2.2
  unfold IsBadPlaq at hb
  rcases hb with hb | hb | hb | hb
  · exact Finset.mem_union_right _ (badPlaq_mem_unionQ_self hq hr hb)
  · exact Finset.mem_union_right _ (badPlaq_mem_unionQ_up h hd hq hr hb)
  · exact Finset.mem_union_left _ (badPlaq_mem_unionR_self hq hr hb)
  · exact Finset.mem_union_left _ (badPlaq_mem_unionR_up h hd hq hr hb)

/-- **(L5), second inequality.** `#bad ≤ 2 #{large edges}`. -/
theorem card_badPlaquettes_le {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) (η : ℝ) :
    (badPlaquettes d ζ η).card ≤ 2 * ((largeEdgesR d ζ η).card + (largeEdgesQ d ζ η).card) := by
  have h1 : (badPlaquettes d ζ η).card ≤
      ((largeEdgesR d ζ η).biUnion (badPlaq_incR d) ∪
        (largeEdgesQ d ζ η).biUnion (badPlaq_incQ d)).card :=
    Finset.card_le_card (badPlaq_subset_union h hd η)
  have h2 : ((largeEdgesR d ζ η).biUnion (badPlaq_incR d) ∪
        (largeEdgesQ d ζ η).biUnion (badPlaq_incQ d)).card ≤
      ((largeEdgesR d ζ η).biUnion (badPlaq_incR d)).card +
        ((largeEdgesQ d ζ η).biUnion (badPlaq_incQ d)).card :=
    Finset.card_union_le _ _
  have h3 : ((largeEdgesR d ζ η).biUnion (badPlaq_incR d)).card ≤ 2 * (largeEdgesR d ζ η).card :=
    card_biUnion_le_two_mul (largeEdgesR d ζ η) (badPlaq_incR d)
      (fun e _ => badPlaq_card_incR_le d e)
  have h4 : ((largeEdgesQ d ζ η).biUnion (badPlaq_incQ d)).card ≤ 2 * (largeEdgesQ d ζ η).card :=
    card_biUnion_le_two_mul (largeEdgesQ d ζ η) (badPlaq_incQ d)
      (fun e _ => badPlaq_card_incQ_le d e)
  first | omega | linarith

/-- **There is a bad plaquette** (total charge one): for a twisted array with `0 < d` and
`4η + 2π/d² < 2π`, otherwise every plaquette of the square would be neutral. -/
theorem badPlaquettes_nonempty {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) {η : ℝ}
    (hη : 4 * η + 2 * Real.pi / (d : ℝ) ^ 2 < 2 * Real.pi) : (badPlaquettes d ζ η).Nonempty := by
  by_contra hne
  have hzero : ∀ q ∈ Finset.range d, ∀ r ∈ Finset.range d,
      plaquetteCharge d ζ (q : ℤ) (r : ℤ) = 0 := by
    intro q hq r hr
    apply plaquetteCharge_eq_zero_of_not_bad h.norm_eq_one hη
    intro hb
    exact hne ⟨(q, r), mem_badPlaquettes_iff.mpr ⟨Finset.mem_range.mp hq, Finset.mem_range.mp hr, hb⟩⟩
  have hsum : ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d, plaquetteCharge d ζ (q : ℤ) (r : ℤ) = 0 :=
    Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr => hzero q hq r hr
  have h1 : (1 : ℤ) = 0 := (total_charge_one h hd).symm.trans hsum
  first | omega | exact one_ne_zero h1

end BLT

end

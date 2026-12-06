module

public import BLTAudit.Basic
public import BLTAudit.DiscreteStokes
public import BLTAudit.TotalCharge

@[expose] public section

/-!
# J5. Discrete Stokes for any finite set of plaquettes: the chain `D_C` of (L12) (§4.2)

Paper §4.2, proof of Lemma 4.2. The cellular two-chain `D_C` is the set of unit plaquettes whose
centres lie in the ball, and the proof uses discrete Stokes "including all interior bad edges":

  `∑_{e ⊂ ∂D_C} b_e = ∑_{e ⊂ ∂D_C} (a_e − A′_e) = 2π ∑_{p ∈ D_C} n_p`.

G3 (`BLTAudit/DiscreteStokes.lean`) proved discrete Stokes (the oriented plaquette sums over the
chain add up to the oriented sum over its boundary edges) only for rectangles, and the last two
equalities of the paper's display, for any finite `D`, as `sum_plaquette_gauge`. Here `D` is any
finite set of plaquettes `p = (q, r)`, oriented `+q, +r, −q, −r` as in (L3), and `E` is any finite
set of edges containing `p`, `(p.1, p.2 + 1)` and `(p.1 + 1, p.2)` for every `p ∈ D`. The `q`-edge
`e` is the bottom edge of the plaquette `e` and the top edge of `(e.1, e.2 − 1)`; the `r`-edge `e`
is the left edge of the plaquette `e` and the right edge of `(e.1 − 1, e.2)`.

* `cellInd D e`: the indicator `χ_D e = if e ∈ D then 1 else 0`, with `cellInd_of_mem` and
  `cellInd_of_notMem`;
* `cellInd_sub_eq_zero_of_iff`: if `e` and `e′` are both in `D` or both outside it, then
  `χ_D e − χ_D e′ = 0`, so an edge whose two plaquettes are both in `D` or both outside it has
  coefficient `0` below and only the edges of `∂D` count;
* `sum_mul_cellInd_comp`: for mutually inverse maps `σ τ` of `ℤ × ℤ` with `τ D ⊆ E`,
  `∑ e ∈ E, f e * χ_D (σ e) = ∑ p ∈ D, f (τ p)` (restrict to `{e ∈ E | σ e ∈ D}` by
  `Finset.sum_filter`, then biject with `D` by `Finset.sum_nbij'`);
* `stokes_cells`: for `bq br : ℤ → ℤ → ℝ`,
  `∑ p ∈ D, (bq p.1 p.2 + br (p.1 + 1) p.2 − bq p.1 (p.2 + 1) − br p.1 p.2)`
  `= ∑ e ∈ E, (bq e.1 e.2 * (χ_D e − χ_D (e.1, e.2 − 1))`
  `+ br e.1 e.2 * (χ_D (e.1 − 1, e.2) − χ_D e))`
  (each of the four sums is rewritten over `E` by `sum_mul_cellInd_comp`);
* `stokes_cells_gauge`: if `aq ar` and the integers `N` satisfy (L3) on `D` (the hypothesis of
  `sum_plaquette_gauge` of G3), the boundary sum of `bq q r = aq q r − gaugeQ d c r`, `br = ar` is
  `2π ∑ p ∈ D, N p.1 p.2`;
* `stokes_cells_zak`: for a unit-modulus `ζ`, the boundary sum of `aQ d ζ − gaugeQ d c`, `aR ζ` is
  `2π ∑ p ∈ D, plaquetteCharge d ζ p.1 p.2` (`plaquetteCharge_spec` of B3). This is the second half
  of the item's `stokes_cells_gauge`, stated as its own theorem (as `stokes_rect_zak` in G3).

No property of `d` is used. The integer sums are taken in `ℤ` and cast.

What this file does NOT prove: the principal-branch identity `b_e = a_e − A′_e` for the gauged
array (here `b` is defined as `a − A′`); that the boundary edges of the chain of a disk lie in a
good collar; the interpolated `S¹`-valued map, its degree, and the homology of `∂D_C` with the
circle `C`, so the left side `2π deg(u|C)` of (L12) is not related to the boundary sum; (L12) and
Lemma 4.2 themselves; the ball-growth argument (L14)–(L16). Hence it proves neither [HL],
Theorem 4.1 nor Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- The indicator `χ_D e` of a finite set `D` of plaquettes. -/
def cellInd (D : Finset (ℤ × ℤ)) (e : ℤ × ℤ) : ℝ :=
  if e ∈ D then 1 else 0

/-- `χ_D e = 1` for `e ∈ D`. -/
theorem cellInd_of_mem {D : Finset (ℤ × ℤ)} {e : ℤ × ℤ} (h : e ∈ D) : cellInd D e = 1 := by
  first
    | exact if_pos h
    | (unfold cellInd; exact if_pos h)
    | simp [cellInd, h]

/-- `χ_D e = 0` for `e ∉ D`. -/
theorem cellInd_of_notMem {D : Finset (ℤ × ℤ)} {e : ℤ × ℤ} (h : e ∉ D) : cellInd D e = 0 := by
  first
    | exact if_neg h
    | (unfold cellInd; exact if_neg h)
    | simp [cellInd, h]

/-- An edge whose two plaquettes `e`, `e′` are both in `D` or both outside it has coefficient `0`
in the boundary sum of `stokes_cells`. -/
theorem cellInd_sub_eq_zero_of_iff {D : Finset (ℤ × ℤ)} {e e' : ℤ × ℤ} (h : e ∈ D ↔ e' ∈ D) :
    cellInd D e - cellInd D e' = 0 := by
  by_cases he : e ∈ D
  · have he' : e' ∈ D := h.mp he
    rw [cellInd_of_mem he, cellInd_of_mem he', sub_self]
  · have he' : e' ∉ D := fun h' => he (h.mpr h')
    rw [cellInd_of_notMem he, cellInd_of_notMem he', sub_self]

/-- Reindexing against the indicator: for mutually inverse maps `σ τ` of `ℤ × ℤ` with `τ p ∈ E`
for `p ∈ D`, `∑ e ∈ E, f e * χ_D (σ e) = ∑ p ∈ D, f (τ p)`. -/
theorem sum_mul_cellInd_comp (f : ℤ × ℤ → ℝ) (σ τ : ℤ × ℤ → ℤ × ℤ) (D E : Finset (ℤ × ℤ))
    (hστ : ∀ p, σ (τ p) = p) (hτσ : ∀ e, τ (σ e) = e) (hτ : ∀ p ∈ D, τ p ∈ E) :
    ∑ e ∈ E, f e * cellInd D (σ e) = ∑ p ∈ D, f (τ p) := by
  have hpt : ∀ e, f e * cellInd D (σ e) = if σ e ∈ D then f e else 0 := by
    intro e
    by_cases hm : σ e ∈ D
    · first
        | rw [cellInd_of_mem hm, if_pos hm, mul_one]
        | simp [cellInd, hm]
    · first
        | rw [cellInd_of_notMem hm, if_neg hm, mul_zero]
        | simp [cellInd, hm]
  have hfilt : ∑ e ∈ E, f e * cellInd D (σ e) = ∑ e ∈ E.filter (fun e => σ e ∈ D), f e := by
    first
      | (rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => hpt e)
      | simp only [Finset.sum_filter, hpt]
  have hi : ∀ p ∈ D, τ p ∈ E.filter (fun e => σ e ∈ D) := by
    intro p hp
    first
      | (rw [Finset.mem_filter, hστ p]; exact ⟨hτ p hp, hp⟩)
      | exact Finset.mem_filter.mpr ⟨hτ p hp, by simpa only [hστ] using hp⟩
      | (simp only [Finset.mem_filter, hστ]; exact ⟨hτ p hp, hp⟩)
  have hj : ∀ e ∈ E.filter (fun e => σ e ∈ D), σ e ∈ D := fun e he =>
    (Finset.mem_filter.mp he).2
  have hbij : ∑ p ∈ D, f (τ p) = ∑ e ∈ E.filter (fun e => σ e ∈ D), f e := by
    first
      | exact Finset.sum_nbij' τ σ hi hj (fun p _ => hστ p) (fun e _ => hτσ e) (fun p _ => rfl)
      | exact Finset.sum_bij' (fun p _ => τ p) (fun e _ => σ e) hi hj (fun p _ => hστ p)
          (fun e _ => hτσ e) (fun p _ => rfl)
  rw [hfilt, hbij]

/-- **J5, discrete Stokes for any finite set of plaquettes.** If `E` contains `p`,
`(p.1, p.2 + 1)` and `(p.1 + 1, p.2)` for every `p ∈ D`, the oriented plaquette sums of `bq`, `br`
over `D` add up to the sum over `E` of the edge numbers weighted by `χ_D` of the plaquette on the
left of the edge minus `χ_D` of the plaquette on its right; these weights vanish off `∂D`. -/
theorem stokes_cells (bq br : ℤ → ℤ → ℝ) (D E : Finset (ℤ × ℤ))
    (hE : ∀ p ∈ D, p ∈ E ∧ (p.1, p.2 + 1) ∈ E ∧ (p.1 + 1, p.2) ∈ E) :
    ∑ p ∈ D, (bq p.1 p.2 + br (p.1 + 1) p.2 - bq p.1 (p.2 + 1) - br p.1 p.2) =
      ∑ e ∈ E, (bq e.1 e.2 * (cellInd D e - cellInd D (e.1, e.2 - 1)) +
        br e.1 e.2 * (cellInd D (e.1 - 1, e.2) - cellInd D e)) := by
  have i1 : ∀ p : ℤ × ℤ, (p.1, p.2 + 1 - 1) = p := fun p => by
    first
      | exact Prod.ext rfl (add_sub_cancel_right p.2 1)
      | exact Prod.ext rfl (show p.2 + 1 - 1 = p.2 by omega)
      | simp
  have i2 : ∀ e : ℤ × ℤ, (e.1, e.2 - 1 + 1) = e := fun e => by
    first
      | exact Prod.ext rfl (sub_add_cancel e.2 1)
      | exact Prod.ext rfl (show e.2 - 1 + 1 = e.2 by omega)
      | simp
  have i3 : ∀ p : ℤ × ℤ, (p.1 + 1 - 1, p.2) = p := fun p => by
    first
      | exact Prod.ext (add_sub_cancel_right p.1 1) rfl
      | exact Prod.ext (show p.1 + 1 - 1 = p.1 by omega) rfl
      | simp
  have i4 : ∀ e : ℤ × ℤ, (e.1 - 1 + 1, e.2) = e := fun e => by
    first
      | exact Prod.ext (sub_add_cancel e.1 1) rfl
      | exact Prod.ext (show e.1 - 1 + 1 = e.1 by omega) rfl
      | simp
  have h1 : ∑ e ∈ E, bq e.1 e.2 * cellInd D e = ∑ p ∈ D, bq p.1 p.2 :=
    sum_mul_cellInd_comp (fun e => bq e.1 e.2) (fun e => e) (fun e => e) D E
      (fun _ => rfl) (fun _ => rfl) fun p hp => (hE p hp).1
  have h2 : ∑ e ∈ E, bq e.1 e.2 * cellInd D (e.1, e.2 - 1) = ∑ p ∈ D, bq p.1 (p.2 + 1) :=
    sum_mul_cellInd_comp (fun e => bq e.1 e.2) (fun e => (e.1, e.2 - 1))
      (fun p => (p.1, p.2 + 1)) D E i1 i2 fun p hp => (hE p hp).2.1
  have h3 : ∑ e ∈ E, br e.1 e.2 * cellInd D (e.1 - 1, e.2) = ∑ p ∈ D, br (p.1 + 1) p.2 :=
    sum_mul_cellInd_comp (fun e => br e.1 e.2) (fun e => (e.1 - 1, e.2))
      (fun p => (p.1 + 1, p.2)) D E i3 i4 fun p hp => (hE p hp).2.2
  have h4 : ∑ e ∈ E, br e.1 e.2 * cellInd D e = ∑ p ∈ D, br p.1 p.2 :=
    sum_mul_cellInd_comp (fun e => br e.1 e.2) (fun e => e) (fun e => e) D E
      (fun _ => rfl) (fun _ => rfl) fun p hp => (hE p hp).1
  have hL : ∑ p ∈ D, (bq p.1 p.2 + br (p.1 + 1) p.2 - bq p.1 (p.2 + 1) - br p.1 p.2) =
      ∑ p ∈ D, bq p.1 p.2 + ∑ p ∈ D, br (p.1 + 1) p.2 - ∑ p ∈ D, bq p.1 (p.2 + 1) -
        ∑ p ∈ D, br p.1 p.2 := by
    first
      | (rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]; done)
      | simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hR : ∑ e ∈ E, (bq e.1 e.2 * (cellInd D e - cellInd D (e.1, e.2 - 1)) +
        br e.1 e.2 * (cellInd D (e.1 - 1, e.2) - cellInd D e)) =
      ∑ e ∈ E, bq e.1 e.2 * cellInd D e - ∑ e ∈ E, bq e.1 e.2 * cellInd D (e.1, e.2 - 1) +
        (∑ e ∈ E, br e.1 e.2 * cellInd D (e.1 - 1, e.2) -
          ∑ e ∈ E, br e.1 e.2 * cellInd D e) := by
    first
      | (rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun e _ => by ring)
      | simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  first
    | (rw [hL, hR, h1, h2, h3, h4]; ring)
    | linarith [hL, hR, h1, h2, h3, h4]

/-- **J5, the boundary sum in the local gauge.** If `aq`, `ar` and the integers `N` satisfy the
plaquette identity (L3) on `D`, the boundary sum of `stokes_cells` for
`bq q r = aq q r − gaugeQ d c r`, `br = ar` is `2π ∑ p ∈ D, N p.1 p.2`. -/
theorem stokes_cells_gauge {d : ℕ} (aq ar : ℤ → ℤ → ℝ) (N : ℤ → ℤ → ℤ) (c : ℝ)
    (D E : Finset (ℤ × ℤ))
    (hE : ∀ p ∈ D, p ∈ E ∧ (p.1, p.2 + 1) ∈ E ∧ (p.1 + 1, p.2) ∈ E)
    (hN : ∀ p ∈ D, aq p.1 p.2 + ar (p.1 + 1) p.2 - aq p.1 (p.2 + 1) - ar p.1 p.2 =
      -(2 * Real.pi / (d : ℝ) ^ 2) + 2 * Real.pi * (N p.1 p.2 : ℝ)) :
    ∑ e ∈ E, ((aq e.1 e.2 - gaugeQ d c e.2) * (cellInd D e - cellInd D (e.1, e.2 - 1)) +
        ar e.1 e.2 * (cellInd D (e.1 - 1, e.2) - cellInd D e)) =
      2 * Real.pi * ((∑ p ∈ D, N p.1 p.2 : ℤ) : ℝ) := by
  have hS : ∑ p ∈ D, ((aq p.1 p.2 - gaugeQ d c p.2) + ar (p.1 + 1) p.2 -
        (aq p.1 (p.2 + 1) - gaugeQ d c (p.2 + 1)) - ar p.1 p.2) =
      ∑ e ∈ E, ((aq e.1 e.2 - gaugeQ d c e.2) * (cellInd D e - cellInd D (e.1, e.2 - 1)) +
        ar e.1 e.2 * (cellInd D (e.1 - 1, e.2) - cellInd D e)) :=
    stokes_cells (fun q r => aq q r - gaugeQ d c r) ar D E hE
  exact hS.symm.trans (sum_plaquette_gauge aq ar N c D hN)

/-- **J5 for the Zak edge numbers.** For a unit-modulus array `ζ`, the boundary sum of
`stokes_cells` for `bq = aQ d ζ − gaugeQ d c`, `br = aR ζ` is `2π` times the sum over `D` of the
plaquette integers `plaquetteCharge d ζ` of B3. -/
theorem stokes_cells_zak (d : ℕ) (ζ : ℤ × ℤ → ℂ) (hζ : ∀ p, ‖ζ p‖ = 1) (c : ℝ)
    (D E : Finset (ℤ × ℤ))
    (hE : ∀ p ∈ D, p ∈ E ∧ (p.1, p.2 + 1) ∈ E ∧ (p.1 + 1, p.2) ∈ E) :
    ∑ e ∈ E, ((aQ d ζ e.1 e.2 - gaugeQ d c e.2) * (cellInd D e - cellInd D (e.1, e.2 - 1)) +
        aR ζ e.1 e.2 * (cellInd D (e.1 - 1, e.2) - cellInd D e)) =
      2 * Real.pi * ((∑ p ∈ D, plaquetteCharge d ζ p.1 p.2 : ℤ) : ℝ) :=
  stokes_cells_gauge (d := d) (aQ d ζ) (aR ζ) (plaquetteCharge d ζ) c D E hE fun p _ =>
    plaquetteCharge_spec d ζ hζ p.1 p.2

end BLT

end

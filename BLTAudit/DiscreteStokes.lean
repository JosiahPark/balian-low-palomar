module

public import BLTAudit.Basic
public import BLTAudit.TotalCharge
public import BLTAudit.GoodPlaquette

@[expose] public section

/-!
# G3. Discrete Stokes on a rectangle: the rectangular case of the computation in (L12) (§4.2)

Paper §4.2, proof of Lemma 4.2. For a cellular two-chain `D_C` of unit plaquettes the paper
computes, with `a_e` the covariant edge numbers, `n_p` the plaquette integers of (L3) and `A′` the
local gauge `A′q (q, r) = 2π (r − r₀) / d²`, `A′r = 0` of (L7),

  `∑_{e ⊂ ∂D_C} b_e = ∑_{e ⊂ ∂D_C} (a_e − A′_e)`
  `= −2π #D_C / d² + 2π ∑_{p ∈ D_C} n_p − (−2π #D_C / d²) = 2π ∑_{p ∈ D_C} n_p`.

This file proves that computation when the chain is the rectangle `[q₀, q₀ + m] × [r₀, r₀ + n]`,
for abstract edge numbers. A plaquette is oriented `+q, +r, −q, −r`, as in (L3).

* `stokes_rect`: for `bq br : ℤ → ℤ → ℝ`, integers `q₀ r₀` and naturals `m n`, the sum over the
  `m * n` plaquettes of the rectangle of the oriented plaquette sums
  `bq q r + br (q + 1) r − bq q (r + 1) − br q r` equals the oriented boundary sum
  `∑ i < m, (bq (q₀ + i) r₀ − bq (q₀ + i) (r₀ + n))`
  `+ ∑ j < n, (br (q₀ + m) (r₀ + j) − br q₀ (r₀ + j))`
  (bottom and top `q`-edges, right and left `r`-edges). The interior edges cancel by telescoping
  in each variable (`sum_range_sub_succ_shift`, `sum_range_succ_sub_shift`).
* `gaugeQ d c r = 2π (r − c) / d²`: the `q`-component of the local gauge, for any real `c` (the
  paper takes `c = r₀`, the second coordinate of the lifted centre); the `r`-component is `0`.
  `gaugeQ_succ_sub`: `gaugeQ d c (r + 1) − gaugeQ d c r = 2π / d²`, so the circulation of the gauge
  around a plaquette is `−2π / d²`.
* `plaquette_gauge_sum`: if four reals satisfy (L3) with the integer `n`, then after subtracting
  the gauge from the two `q`-edges their oriented sum is `2π n` (the paper's `∂_p b = 2π n_p`).
* `stokes_rect_gauge`: if `aq ar : ℤ → ℤ → ℝ` and `N : ℤ → ℤ → ℤ` satisfy (L3),
  `aq q r + ar (q + 1) r − aq q (r + 1) − ar q r = −2π / d² + 2π N q r`, on the plaquettes of the
  rectangle, then the boundary sum of `bq q r = aq q r − gaugeQ d c r`, `br = ar` equals
  `2π ∑ i < m, ∑ j < n, N (q₀ + i) (r₀ + j)`. This is item G3.
* `stokes_rect_gauge_eq_zero`: the same boundary sum is `0` when (L3) holds with `n = 0` on every
  plaquette of the rectangle.

Not in the roadmap item:

* `stokes_rect_edges` and `gauge_boundary_rect`: the two terms of the middle line of the display,
  for the rectangle, where `#D = m n`. Under (L3) the boundary sum of `aq`, `ar` is
  `−(2π / d²) (m n) + 2π ∑ N`, and the boundary sum of the gauge is `−(2π / d²) (m n)`.
  `stokes_rect_gauge` is their difference (it is proved directly, from `plaquette_gauge_sum`).
  `stokes_rect_edges` uses `sum_range_const_add_mul` of B3.
* `sum_plaquette_gauge`: for an arbitrary finite set `D` of plaquettes on which (L3) holds, the
  sum over `D` of the gauged plaquette sums is `2π ∑_{p ∈ D} N p`: the last two equalities of the
  display above (the gauge flux `−2π #D / d²` cancels), for any chain. The first equality, that
  this sum is a sum over the edges of `∂D`, is proved here only for rectangles.
* `stokes_rect_zak`: for a unit-modulus array `ζ`, the boundary sum of `aQ d ζ − gaugeQ d c`,
  `aR ζ` around the rectangle is `2π` times the sum of `plaquetteCharge d ζ` (B3) inside.
* `stokes_rect_zak_eq_zero_of_small`: if moreover the four edge numbers of every plaquette of the
  rectangle have modulus `< η` with `4η + 2π / d² < 2π` (all plaquettes good, B4), that boundary
  sum is `0`.

In the roadmap item `n` names both a side of the rectangle and the plaquette integers; here the
sides are `m n : ℕ` and the integers are `N : ℤ → ℤ → ℤ`. The integer sum is taken in `ℤ` and cast.
No property of `d` is used (for `d = 0` Lean's `x / 0 = 0` makes the gauge vanish).

What this file does NOT prove: the principal-branch identity `b_e = a_e − A′_e` for the gauged
array `ζ′(q, r) = e^{2πi q r₀ / d²} ζ(q, r)` (here `b` is defined as `a − A′`, and no `ζ′` appears);
the bound (L7) on the gauge; the cellular chain of a disk, that its boundary edges lie in a good
collar, or any chain that is not a rectangle; the interpolated `S¹`-valued map and its degree, so
the left side `2π deg(u|C)` of (L12) is not related to the boundary sum; Lemma 4.2 itself. It
proves nothing toward [HU], and neither [HL], Theorem 4.1 nor Theorem 1.1: F4 and H3 keep [HL] as
a named hypothesis.
-/

noncomputable section

open Finset

namespace BLT

/-- Telescoping in the second variable: `∑ j < n, (F (a + j) − F (a + j + 1)) = F a − F (a + n)`
for a function on `ℤ`. -/
theorem sum_range_sub_succ_shift (F : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ j ∈ range n, (F (a + (j : ℤ)) - F (a + (j : ℤ) + 1)) = F a - F (a + (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by
      push_cast
      ring
    rw [Finset.sum_range_succ, ih, hk]
    ring

/-- Telescoping in the first variable: `∑ i < n, (F (a + i + 1) − F (a + i)) = F (a + n) − F a`
for a function on `ℤ`. -/
theorem sum_range_succ_sub_shift (F : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ range n, (F (a + (i : ℤ) + 1) - F (a + (i : ℤ))) = F (a + (n : ℤ)) - F a := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by
      push_cast
      ring
    rw [Finset.sum_range_succ, ih, hk]
    ring

/-- **G3, discrete Stokes on a rectangle.** The oriented plaquette sums of `bq`, `br` over the
`m * n` plaquettes of the rectangle `[q₀, q₀ + m] × [r₀, r₀ + n]` add up to the oriented sum over
its boundary: bottom `q`-edges minus top `q`-edges, plus right `r`-edges minus left `r`-edges. -/
theorem stokes_rect (bq br : ℤ → ℤ → ℝ) (q₀ r₀ : ℤ) (m n : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range n,
        (bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) + br (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) -
          bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1) - br (q₀ + (i : ℤ)) (r₀ + (j : ℤ))) =
      ∑ i ∈ range m, (bq (q₀ + (i : ℤ)) r₀ - bq (q₀ + (i : ℤ)) (r₀ + (n : ℤ))) +
        ∑ j ∈ range n, (br (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - br q₀ (r₀ + (j : ℤ))) := by
  have hsplit : ∑ i ∈ range m, ∑ j ∈ range n,
      (bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) + br (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) -
        bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1) - br (q₀ + (i : ℤ)) (r₀ + (j : ℤ))) =
      ∑ i ∈ range m, ∑ j ∈ range n,
          (bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) - bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1)) +
        ∑ i ∈ range m, ∑ j ∈ range n,
          (br (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) - br (q₀ + (i : ℤ)) (r₀ + (j : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hq : ∑ i ∈ range m, ∑ j ∈ range n,
      (bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) - bq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1)) =
      ∑ i ∈ range m, (bq (q₀ + (i : ℤ)) r₀ - bq (q₀ + (i : ℤ)) (r₀ + (n : ℤ))) :=
    Finset.sum_congr rfl fun i _ =>
      sum_range_sub_succ_shift (fun r : ℤ => bq (q₀ + (i : ℤ)) r) r₀ n
  have hr : ∑ i ∈ range m, ∑ j ∈ range n,
      (br (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) - br (q₀ + (i : ℤ)) (r₀ + (j : ℤ))) =
      ∑ j ∈ range n, (br (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - br q₀ (r₀ + (j : ℤ))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      sum_range_succ_sub_shift (fun q : ℤ => br q (r₀ + (j : ℤ))) q₀ m
  rw [hsplit, hq, hr]

/-- The boundary sum of the edge numbers themselves, `∑_{e ⊂ ∂D} a_e = −2π #D / d² + 2π ∑_p n_p`
with `#D = m * n`: if `aq`, `ar` and the integers `N` satisfy the plaquette identity (L3) on the
plaquettes of the rectangle `[q₀, q₀ + m] × [r₀, r₀ + n]`, the oriented boundary sum of `aq`, `ar`
is `−(2π / d²) (m n) + 2π ∑ N`. Not in the roadmap item. -/
theorem stokes_rect_edges {d : ℕ} (aq ar : ℤ → ℤ → ℝ) (N : ℤ → ℤ → ℤ) (q₀ r₀ : ℤ) (m n : ℕ)
    (hN : ∀ i ∈ range m, ∀ j ∈ range n,
      aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) + ar (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) -
          aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1) - ar (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) =
        -(2 * Real.pi / (d : ℝ) ^ 2) +
          2 * Real.pi * (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ)) :
    ∑ i ∈ range m, (aq (q₀ + (i : ℤ)) r₀ - aq (q₀ + (i : ℤ)) (r₀ + (n : ℤ))) +
        ∑ j ∈ range n, (ar (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - ar q₀ (r₀ + (j : ℤ))) =
      -(2 * Real.pi / (d : ℝ) ^ 2) * ((m : ℝ) * (n : ℝ)) +
        2 * Real.pi *
          ((∑ i ∈ range m, ∑ j ∈ range n, N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℤ) : ℝ) := by
  have hcast : ((∑ i ∈ range m, ∑ j ∈ range n, N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℤ) : ℝ) =
      ∑ i ∈ range m, ∑ j ∈ range n, (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.cast_sum _ _
  have hinner : ∀ i ∈ range m, ∑ j ∈ range n,
      (aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) + ar (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) -
        aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1) - ar (q₀ + (i : ℤ)) (r₀ + (j : ℤ))) =
      (n : ℝ) * -(2 * Real.pi / (d : ℝ) ^ 2) +
        2 * Real.pi * ∑ j ∈ range n, (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ) := fun i hi =>
    (Finset.sum_congr rfl fun j hj => hN i hi j hj).trans
      (sum_range_const_add_mul n (-(2 * Real.pi / (d : ℝ) ^ 2)) (2 * Real.pi)
        fun j => (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ))
  have houter : ∑ i ∈ range m, ((n : ℝ) * -(2 * Real.pi / (d : ℝ) ^ 2) +
        2 * Real.pi * ∑ j ∈ range n, (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ)) =
      (m : ℝ) * ((n : ℝ) * -(2 * Real.pi / (d : ℝ) ^ 2)) +
        2 * Real.pi * ∑ i ∈ range m, ∑ j ∈ range n, (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ) :=
    sum_range_const_add_mul m ((n : ℝ) * -(2 * Real.pi / (d : ℝ) ^ 2)) (2 * Real.pi)
      fun i => ∑ j ∈ range n, (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ)
  rw [← stokes_rect aq ar q₀ r₀ m n, Finset.sum_congr rfl hinner, houter, hcast]
  ring

/-- The `q`-component of the local gauge of §4.2, `A′q (q, r) = 2π (r − c) / d²`. It does not
depend on `q`; the `r`-component of the gauge is `0`. The paper takes `c = r₀`, the second
coordinate of the lifted centre of the disk. -/
def gaugeQ (d : ℕ) (c : ℝ) (r : ℤ) : ℝ :=
  2 * Real.pi * ((r : ℝ) - c) / (d : ℝ) ^ 2

/-- One step of the gauge in `r`: `A′q (r + 1) − A′q (r) = 2π / d²`. Since the gauge has no
`r`-component, its circulation around a plaquette oriented `+q, +r, −q, −r` is `−2π / d²`. -/
theorem gaugeQ_succ_sub (d : ℕ) (c : ℝ) (r : ℤ) :
    gaugeQ d c (r + 1) - gaugeQ d c r = 2 * Real.pi / (d : ℝ) ^ 2 := by
  unfold gaugeQ
  push_cast
  ring

/-- The gauge along the boundary of the rectangle `[q₀, q₀ + m] × [r₀, r₀ + n]`. Only the bottom
and the top `q`-edges carry it, and their oriented sum is `−(2π / d²) (m n)`: the circulation
`−2π #D / d²` of `A′` around the rectangle. Not in the roadmap item. -/
theorem gauge_boundary_rect (d : ℕ) (c : ℝ) (r₀ : ℤ) (m n : ℕ) :
    ∑ _i ∈ range m, (gaugeQ d c r₀ - gaugeQ d c (r₀ + (n : ℤ))) =
      -(2 * Real.pi / (d : ℝ) ^ 2) * ((m : ℝ) * (n : ℝ)) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold gaugeQ
  push_cast
  ring

/-- The gauged plaquette sum, `∂_p b = 2π n_p`: if four reals satisfy the plaquette identity (L3)
with the integer `n`, then with the gauge subtracted from the two `q`-edges (at heights `r` and
`r + 1`) their oriented sum is `2π n`. -/
theorem plaquette_gauge_sum {d : ℕ} {c x₁ x₂ x₃ x₄ : ℝ} {n : ℤ} (r : ℤ)
    (h : x₁ + x₂ - x₃ - x₄ = -(2 * Real.pi / (d : ℝ) ^ 2) + 2 * Real.pi * (n : ℝ)) :
    (x₁ - gaugeQ d c r) + x₂ - (x₃ - gaugeQ d c (r + 1)) - x₄ = 2 * Real.pi * (n : ℝ) := by
  have hg : gaugeQ d c (r + 1) - gaugeQ d c r = 2 * Real.pi / (d : ℝ) ^ 2 := gaugeQ_succ_sub d c r
  linarith

/-- The gauged plaquette sums over an arbitrary finite set `D` of plaquettes on which (L3) holds
add up to `2π ∑_{p ∈ D} N p`: the gauge flux `−2π #D / d²` cancels the constants of (L3). Not in
the roadmap item. -/
theorem sum_plaquette_gauge {d : ℕ} (aq ar : ℤ → ℤ → ℝ) (N : ℤ → ℤ → ℤ) (c : ℝ)
    (D : Finset (ℤ × ℤ))
    (hN : ∀ p ∈ D, aq p.1 p.2 + ar (p.1 + 1) p.2 - aq p.1 (p.2 + 1) - ar p.1 p.2 =
      -(2 * Real.pi / (d : ℝ) ^ 2) + 2 * Real.pi * (N p.1 p.2 : ℝ)) :
    ∑ p ∈ D, ((aq p.1 p.2 - gaugeQ d c p.2) + ar (p.1 + 1) p.2 -
        (aq p.1 (p.2 + 1) - gaugeQ d c (p.2 + 1)) - ar p.1 p.2) =
      2 * Real.pi * ((∑ p ∈ D, N p.1 p.2 : ℤ) : ℝ) := by
  rw [Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => plaquette_gauge_sum p.2 (hN p hp)

/-- **G3, the boundary sum in the local gauge.** If `aq`, `ar` and the integers `N` satisfy the
plaquette identity (L3) on the plaquettes of the rectangle `[q₀, q₀ + m] × [r₀, r₀ + n]`, then the
oriented boundary sum of `bq q r = aq q r − gaugeQ d c r`, `br = ar` equals `2π` times the sum of
`N` over the plaquettes of the rectangle. -/
theorem stokes_rect_gauge {d : ℕ} (aq ar : ℤ → ℤ → ℝ) (N : ℤ → ℤ → ℤ) (c : ℝ) (q₀ r₀ : ℤ)
    (m n : ℕ)
    (hN : ∀ i ∈ range m, ∀ j ∈ range n,
      aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) + ar (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) -
          aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1) - ar (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) =
        -(2 * Real.pi / (d : ℝ) ^ 2) +
          2 * Real.pi * (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ)) :
    ∑ i ∈ range m, ((aq (q₀ + (i : ℤ)) r₀ - gaugeQ d c r₀) -
          (aq (q₀ + (i : ℤ)) (r₀ + (n : ℤ)) - gaugeQ d c (r₀ + (n : ℤ)))) +
        ∑ j ∈ range n, (ar (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - ar q₀ (r₀ + (j : ℤ))) =
      2 * Real.pi *
        ((∑ i ∈ range m, ∑ j ∈ range n, N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℤ) : ℝ) := by
  have hS : ∑ i ∈ range m, ∑ j ∈ range n,
      ((aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) - gaugeQ d c (r₀ + (j : ℤ))) +
          ar (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) -
        (aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1) - gaugeQ d c (r₀ + (j : ℤ) + 1)) -
          ar (q₀ + (i : ℤ)) (r₀ + (j : ℤ))) =
      ∑ i ∈ range m, ((aq (q₀ + (i : ℤ)) r₀ - gaugeQ d c r₀) -
          (aq (q₀ + (i : ℤ)) (r₀ + (n : ℤ)) - gaugeQ d c (r₀ + (n : ℤ)))) +
        ∑ j ∈ range n, (ar (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - ar q₀ (r₀ + (j : ℤ))) :=
    stokes_rect (fun q r : ℤ => aq q r - gaugeQ d c r) ar q₀ r₀ m n
  have hcast : ((∑ i ∈ range m, ∑ j ∈ range n, N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℤ) : ℝ) =
      ∑ i ∈ range m, ∑ j ∈ range n, (N (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.cast_sum _ _
  rw [← hS, hcast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => plaquette_gauge_sum (r₀ + (j : ℤ)) (hN i hi j hj)

/-- If (L3) holds with `n = 0` on every plaquette of the rectangle, the oriented boundary sum of
`bq q r = aq q r − gaugeQ d c r`, `br = ar` is zero. -/
theorem stokes_rect_gauge_eq_zero {d : ℕ} (aq ar : ℤ → ℤ → ℝ) (c : ℝ) (q₀ r₀ : ℤ) (m n : ℕ)
    (h0 : ∀ i ∈ range m, ∀ j ∈ range n,
      aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) + ar (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ)) -
          aq (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1) - ar (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) =
        -(2 * Real.pi / (d : ℝ) ^ 2)) :
    ∑ i ∈ range m, ((aq (q₀ + (i : ℤ)) r₀ - gaugeQ d c r₀) -
          (aq (q₀ + (i : ℤ)) (r₀ + (n : ℤ)) - gaugeQ d c (r₀ + (n : ℤ)))) +
        ∑ j ∈ range n, (ar (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - ar q₀ (r₀ + (j : ℤ))) = 0 := by
  have h := stokes_rect_gauge (d := d) aq ar (fun _ _ => (0 : ℤ)) c q₀ r₀ m n
    (fun i hi j hj => by rw [h0 i hi j hj, Int.cast_zero, mul_zero, add_zero])
  have hsum : ∑ _i ∈ range m, ∑ _j ∈ range n, (0 : ℤ) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_const_zero
  rw [h, hsum, Int.cast_zero, mul_zero]

/-- For a unit-modulus array, the oriented boundary sum of `aQ d ζ − gaugeQ d c`, `aR ζ` around
the rectangle `[q₀, q₀ + m] × [r₀, r₀ + n]` is `2π` times the sum of the plaquette integers
`plaquetteCharge d ζ` of B3 inside it. Not in the roadmap item. -/
theorem stokes_rect_zak (d : ℕ) (ζ : ℤ × ℤ → ℂ) (hζ : ∀ p, ‖ζ p‖ = 1) (c : ℝ) (q₀ r₀ : ℤ)
    (m n : ℕ) :
    ∑ i ∈ range m, ((aQ d ζ (q₀ + (i : ℤ)) r₀ - gaugeQ d c r₀) -
          (aQ d ζ (q₀ + (i : ℤ)) (r₀ + (n : ℤ)) - gaugeQ d c (r₀ + (n : ℤ)))) +
        ∑ j ∈ range n, (aR ζ (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - aR ζ q₀ (r₀ + (j : ℤ))) =
      2 * Real.pi *
        ((∑ i ∈ range m, ∑ j ∈ range n,
          plaquetteCharge d ζ (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) : ℤ) : ℝ) :=
  stokes_rect_gauge (aQ d ζ) (aR ζ) (plaquetteCharge d ζ) c q₀ r₀ m n fun i _ j _ =>
    plaquetteCharge_spec d ζ hζ (q₀ + (i : ℤ)) (r₀ + (j : ℤ))

/-- For a unit-modulus array, if the four edge numbers of every plaquette of the rectangle have
modulus `< η` with `4η + 2π / d² < 2π` (every plaquette is good, B4), the oriented boundary sum
of `aQ d ζ − gaugeQ d c`, `aR ζ` around the rectangle is zero. Not in the roadmap item. -/
theorem stokes_rect_zak_eq_zero_of_small (d : ℕ) (ζ : ℤ × ℤ → ℂ) (hζ : ∀ p, ‖ζ p‖ = 1) (c : ℝ)
    (q₀ r₀ : ℤ) (m n : ℕ) {η : ℝ} (hη : 4 * η + 2 * Real.pi / (d : ℝ) ^ 2 < 2 * Real.pi)
    (hsmall : ∀ i ∈ range m, ∀ j ∈ range n,
      |aQ d ζ (q₀ + (i : ℤ)) (r₀ + (j : ℤ))| < η ∧
        |aR ζ (q₀ + (i : ℤ) + 1) (r₀ + (j : ℤ))| < η ∧
        |aQ d ζ (q₀ + (i : ℤ)) (r₀ + (j : ℤ) + 1)| < η ∧
        |aR ζ (q₀ + (i : ℤ)) (r₀ + (j : ℤ))| < η) :
    ∑ i ∈ range m, ((aQ d ζ (q₀ + (i : ℤ)) r₀ - gaugeQ d c r₀) -
          (aQ d ζ (q₀ + (i : ℤ)) (r₀ + (n : ℤ)) - gaugeQ d c (r₀ + (n : ℤ)))) +
        ∑ j ∈ range n, (aR ζ (q₀ + (m : ℤ)) (r₀ + (j : ℤ)) - aR ζ q₀ (r₀ + (j : ℤ))) = 0 := by
  have hsum : ∑ i ∈ range m, ∑ j ∈ range n,
      plaquetteCharge d ζ (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      plaquetteCharge_eq_zero_of_small d ζ hζ (q₀ + (i : ℤ)) (r₀ + (j : ℤ)) hη
        (hsmall i hi j hj).1 (hsmall i hi j hj).2.1 (hsmall i hi j hj).2.2.1
        (hsmall i hi j hj).2.2.2
  rw [stokes_rect_zak d ζ hζ c q₀ r₀ m n, hsum, Int.cast_zero, mul_zero]

end BLT

end

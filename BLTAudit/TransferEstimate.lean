module

public import BLTAudit.Basic

@[expose] public section

/-!
# G5. Transfer estimate (U14), abstract form (§3.3)

Paper §3.3: with `D_h` the pair of covariant forward differences of (U3), `E_h(v) = ‖D_h v‖²`, and
`δ = W − U`, each difference is a difference of two isometries, so `‖D_h δ‖₂ ≤ 2√2 ‖δ‖₂`, and

  `|E_h(W) − E_h(U)| ≤ 2 ‖D_h U‖₂ ‖D_h δ‖₂ + ‖D_h δ‖₂² = O(h log (1/h))`     (U14)

by (U4) and (U13). This file proves the inequality for two abstract additive isometries of a
seminormed additive commutative group `V` (in particular of any normed one), and the arithmetic
that gives the order `h log (1/h)`:

* `transferEnergy S₁ S₂ v = ‖S₁ v − v‖² + ‖S₂ v − v‖²`, for additive maps `S₁ S₂ : V →+ V`
  (`transferEnergy_nonneg`);
* `transferEnergy_le`: if `‖S₁ x‖ = ‖x‖` and `‖S₂ x‖ = ‖x‖` for all `x`, then
  `transferEnergy S₁ S₂ δ ≤ 8 * ‖δ‖ ^ 2` (the square of `‖D_h δ‖₂ ≤ 2√2 ‖δ‖₂`);
* `abs_transferEnergy_add_sub_le`: with `E = transferEnergy S₁ S₂`,
  `|E (u + δ) − E u| ≤ 2 * Real.sqrt (E u) * Real.sqrt (E δ) + E δ`, for additive maps only: no
  isometry is used here. It comes from `|‖x + y‖² − ‖x‖²| ≤ 2 ‖x‖ ‖y‖ + ‖y‖²` in each component
  (`abs_sq_sub_sq_le`, `abs_norm_add_sq_sub_le`) and Cauchy–Schwarz in `ℝ²`
  (`mul_add_mul_le_sqrt_mul_sqrt`);
* `transfer_estimate`: if moreover `E u ≤ K * L`, `‖δ‖ ^ 2 ≤ K * h ^ 2 * L`, `0 ≤ K`, `0 ≤ L` and
  `0 ≤ h ≤ 1`, then `|E (u + δ) − E u| ≤ (4 * Real.sqrt 2 + 8) * K * h * L`: the shape
  `O(h log (1/h))` of (U14) with `L = log (1/h)`. This is item G5.

Not in the roadmap item:

* `transferEnergy_add_le`: under the hypotheses of `transfer_estimate`,
  `E (u + δ) ≤ K * L + (4 * Real.sqrt 2 + 8) * K * h * L`.

What this file does NOT prove: that the twisted shifts of (U3) are additive isometries of the
space of twisted arrays, or that `E_h` is `transferEnergy` for them; the bound (U13) on
`‖W − U‖`, which is the hypothesis `‖δ‖ ^ 2 ≤ K * h ^ 2 * L` here; (U4), which is the hypothesis
`E u ≤ K * L`; (U14) itself for the arrays `W` and `U` of the paper. It proves nothing toward
[HL], and neither [HU], Theorem 4.1 nor Theorem 1.1: F4 and H3 keep [HU] as a named hypothesis.
-/

noncomputable section

namespace BLT

/-- For nonnegative reals with `c ≤ a + b` and `a ≤ c + b` (the triangle inequalities of
`a = ‖x‖`, `b = ‖y‖`, `c = ‖x + y‖`), `|c² − a²| ≤ 2ab + b²`. -/
theorem abs_sq_sub_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : c ≤ a + b)
    (h2 : a ≤ c + b) : |c ^ 2 - a ^ 2| ≤ 2 * a * b + b ^ 2 := by
  have hac : 0 ≤ a + c := add_nonneg ha hc
  have p1 : (c - a) * (a + c) ≤ b * (a + c) :=
    mul_le_mul_of_nonneg_right (by linarith) hac
  have p2 : (a - c) * (a + c) ≤ b * (a + c) :=
    mul_le_mul_of_nonneg_right (by linarith) hac
  have p3 : b * (a + c) ≤ b * (2 * a + b) := mul_le_mul_of_nonneg_left (by linarith) hb
  rw [abs_le]
  constructor
  · nlinarith [p2, p3]
  · nlinarith [p1, p3]

/-- Cauchy–Schwarz in `ℝ²`: `a₁ b₁ + a₂ b₂ ≤ √(a₁² + a₂²) √(b₁² + b₂²)`. -/
theorem mul_add_mul_le_sqrt_mul_sqrt (a₁ a₂ b₁ b₂ : ℝ) :
    a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have h0 : 0 ≤ a₁ ^ 2 + a₂ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  rw [← Real.sqrt_mul h0]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

variable {V : Type*} [SeminormedAddCommGroup V]

/-- In a seminormed group, `|‖x + y‖² − ‖x‖²| ≤ 2 ‖x‖ ‖y‖ + ‖y‖²`. -/
theorem abs_norm_add_sq_sub_le (x y : V) :
    |‖x + y‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    have h : ‖x + y - y‖ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le (x + y) y
    rwa [add_sub_cancel_right] at h
  exact abs_sq_sub_sq_le (norm_nonneg x) (norm_nonneg y) (norm_nonneg (x + y)) h1 h2

/-- The energy `E v = ‖S₁ v − v‖² + ‖S₂ v − v‖²` of a pair of additive maps: the abstract form of
`E_h(v) = ‖D_h v‖²` in (U3), with `S₁`, `S₂` the two (twisted) shifts. -/
def transferEnergy (S₁ S₂ : V →+ V) (v : V) : ℝ :=
  ‖S₁ v - v‖ ^ 2 + ‖S₂ v - v‖ ^ 2

theorem transferEnergy_nonneg (S₁ S₂ : V →+ V) (v : V) : 0 ≤ transferEnergy S₁ S₂ v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For an additive map, `S (u + δ) − (u + δ) = (S u − u) + (S δ − δ)`. -/
theorem map_add_sub_add (S : V →+ V) (u δ : V) :
    S (u + δ) - (u + δ) = (S u - u) + (S δ - δ) := by
  rw [map_add]
  abel

/-- For an isometric additive map, `‖S δ − δ‖² ≤ 4 ‖δ‖²`. -/
theorem norm_map_sub_sq_le {S : V →+ V} (hS : ∀ x, ‖S x‖ = ‖x‖) (δ : V) :
    ‖S δ - δ‖ ^ 2 ≤ 4 * ‖δ‖ ^ 2 := by
  have h : ‖S δ - δ‖ ≤ 2 * ‖δ‖ := by
    have h' : ‖S δ - δ‖ ≤ ‖S δ‖ + ‖δ‖ := norm_sub_le (S δ) δ
    rw [hS δ] at h'
    linarith
  nlinarith [norm_nonneg (S δ - δ), norm_nonneg δ]

/-- **G5.** For two isometric additive maps, `E δ ≤ 8 ‖δ‖²`: the square of
`‖D_h δ‖₂ ≤ 2√2 ‖δ‖₂`. -/
theorem transferEnergy_le {S₁ S₂ : V →+ V} (h₁ : ∀ x, ‖S₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖S₂ x‖ = ‖x‖)
    (δ : V) : transferEnergy S₁ S₂ δ ≤ 8 * ‖δ‖ ^ 2 := by
  unfold transferEnergy
  linarith [norm_map_sub_sq_le h₁ δ, norm_map_sub_sq_le h₂ δ]

/-- **G5, the inequality in (U14).** For additive maps `S₁ S₂` and `E = transferEnergy S₁ S₂`,
`|E (u + δ) − E u| ≤ 2 √(E u) √(E δ) + E δ`. No isometry is needed. -/
theorem abs_transferEnergy_add_sub_le (S₁ S₂ : V →+ V) (u δ : V) :
    |transferEnergy S₁ S₂ (u + δ) - transferEnergy S₁ S₂ u| ≤
      2 * Real.sqrt (transferEnergy S₁ S₂ u) * Real.sqrt (transferEnergy S₁ S₂ δ) +
        transferEnergy S₁ S₂ δ := by
  have e₁ : |‖S₁ (u + δ) - (u + δ)‖ ^ 2 - ‖S₁ u - u‖ ^ 2| ≤
      2 * ‖S₁ u - u‖ * ‖S₁ δ - δ‖ + ‖S₁ δ - δ‖ ^ 2 := by
    rw [map_add_sub_add]
    exact abs_norm_add_sq_sub_le _ _
  have e₂ : |‖S₂ (u + δ) - (u + δ)‖ ^ 2 - ‖S₂ u - u‖ ^ 2| ≤
      2 * ‖S₂ u - u‖ * ‖S₂ δ - δ‖ + ‖S₂ δ - δ‖ ^ 2 := by
    rw [map_add_sub_add]
    exact abs_norm_add_sq_sub_le _ _
  have hcs : ‖S₁ u - u‖ * ‖S₁ δ - δ‖ + ‖S₂ u - u‖ * ‖S₂ δ - δ‖ ≤
      Real.sqrt (‖S₁ u - u‖ ^ 2 + ‖S₂ u - u‖ ^ 2) *
        Real.sqrt (‖S₁ δ - δ‖ ^ 2 + ‖S₂ δ - δ‖ ^ 2) :=
    mul_add_mul_le_sqrt_mul_sqrt _ _ _ _
  obtain ⟨l₁, r₁⟩ := abs_le.mp e₁
  obtain ⟨l₂, r₂⟩ := abs_le.mp e₂
  unfold transferEnergy
  rw [abs_le]
  constructor <;> linarith

/-- **G5, transfer estimate.** For two isometric additive maps and `E = transferEnergy S₁ S₂`, if
`E u ≤ K L`, `‖δ‖² ≤ K h² L`, `0 ≤ K`, `0 ≤ L` and `0 ≤ h ≤ 1`, then
`|E (u + δ) − E u| ≤ (4√2 + 8) K h L`: the shape `O(h log (1/h))` of (U14) with `L = log (1/h)`. -/
theorem transfer_estimate {S₁ S₂ : V →+ V} (h₁ : ∀ x, ‖S₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖S₂ x‖ = ‖x‖)
    {u δ : V} {K L h : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hu : transferEnergy S₁ S₂ u ≤ K * L) (hδ : ‖δ‖ ^ 2 ≤ K * h ^ 2 * L) :
    |transferEnergy S₁ S₂ (u + δ) - transferEnergy S₁ S₂ u| ≤
      (4 * Real.sqrt 2 + 8) * K * h * L := by
  have hKL : 0 ≤ K * L := mul_nonneg hK hL
  have hs0 : 0 ≤ Real.sqrt (K * L) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (K * L) ^ 2 = K * L := Real.sq_sqrt hKL
  have h20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hEδ : transferEnergy S₁ S₂ δ ≤ 8 * (K * h ^ 2 * L) :=
    (transferEnergy_le h₁ h₂ δ).trans (by linarith)
  have hEδ0 : 0 ≤ transferEnergy S₁ S₂ δ := transferEnergy_nonneg S₁ S₂ δ
  have hsu : Real.sqrt (transferEnergy S₁ S₂ u) ≤ Real.sqrt (K * L) := Real.sqrt_le_sqrt hu
  have hsδ : Real.sqrt (transferEnergy S₁ S₂ δ) ≤ 2 * Real.sqrt 2 * h * Real.sqrt (K * L) := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h20) hh0) hs0, ?_⟩
    have e : (2 * Real.sqrt 2 * h * Real.sqrt (K * L)) ^ 2 = 8 * (K * h ^ 2 * L) := by
      calc (2 * Real.sqrt 2 * h * Real.sqrt (K * L)) ^ 2
          = 4 * Real.sqrt 2 ^ 2 * h ^ 2 * Real.sqrt (K * L) ^ 2 := by ring
        _ = 8 * (K * h ^ 2 * L) := by
          rw [h22, hs2]
          ring
    rw [e]
    exact hEδ
  have hprod : Real.sqrt (transferEnergy S₁ S₂ u) * Real.sqrt (transferEnergy S₁ S₂ δ) ≤
      Real.sqrt (K * L) * (2 * Real.sqrt 2 * h * Real.sqrt (K * L)) :=
    mul_le_mul hsu hsδ (Real.sqrt_nonneg _) hs0
  have hprod' : Real.sqrt (K * L) * (2 * Real.sqrt 2 * h * Real.sqrt (K * L)) =
      2 * Real.sqrt 2 * h * (K * L) := by
    calc Real.sqrt (K * L) * (2 * Real.sqrt 2 * h * Real.sqrt (K * L))
        = 2 * Real.sqrt 2 * h * Real.sqrt (K * L) ^ 2 := by ring
      _ = 2 * Real.sqrt 2 * h * (K * L) := by rw [hs2]
  have hh2 : K * h ^ 2 * L ≤ K * h * L := by
    have hhh : h ^ 2 ≤ h := by nlinarith
    have hstep : h ^ 2 * (K * L) ≤ h * (K * L) := mul_le_mul_of_nonneg_right hhh hKL
    linarith
  have hmain := abs_transferEnergy_add_sub_le S₁ S₂ u δ
  have hfinal : 2 * Real.sqrt (transferEnergy S₁ S₂ u) * Real.sqrt (transferEnergy S₁ S₂ δ) +
      transferEnergy S₁ S₂ δ ≤ (4 * Real.sqrt 2 + 8) * K * h * L := by
    have e1 : 2 * Real.sqrt (transferEnergy S₁ S₂ u) * Real.sqrt (transferEnergy S₁ S₂ δ) =
        2 * (Real.sqrt (transferEnergy S₁ S₂ u) * Real.sqrt (transferEnergy S₁ S₂ δ)) := by ring
    have e2 : (4 * Real.sqrt 2 + 8) * K * h * L =
        2 * (2 * Real.sqrt 2 * h * (K * L)) + 8 * (K * h * L) := by ring
    rw [e1, e2]
    linarith [hprod, hprod'.le, hEδ, hh2]
  exact hmain.trans hfinal

/-- Under the hypotheses of `transfer_estimate`, `E (u + δ) ≤ K L + (4√2 + 8) K h L`. Not in the
roadmap item. -/
theorem transferEnergy_add_le {S₁ S₂ : V →+ V} (h₁ : ∀ x, ‖S₁ x‖ = ‖x‖)
    (h₂ : ∀ x, ‖S₂ x‖ = ‖x‖) {u δ : V} {K L h : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hu : transferEnergy S₁ S₂ u ≤ K * L) (hδ : ‖δ‖ ^ 2 ≤ K * h ^ 2 * L) :
    transferEnergy S₁ S₂ (u + δ) ≤ K * L + (4 * Real.sqrt 2 + 8) * K * h * L := by
  have h := (abs_le.mp (transfer_estimate h₁ h₂ hK hL hh0 hh1 hu hδ)).2
  linarith

end BLT

end

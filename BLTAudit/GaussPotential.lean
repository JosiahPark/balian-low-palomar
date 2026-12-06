module

public import BLTAudit.Basic
public import BLTAudit.PolyGaussChain
public import BLTAudit.PolyGaussBound
public import BLTAudit.SinSquareTaylor

@[expose] public section

/-!
# L3e3b. The potential `4 h⁻² sin² (π h y)` against polynomial–Gaussians

With `V h y = 4 / h² · sin² (π h y)` and `F = polyPhi P` (`F y = P(y) e^{−πy²}`, L3e1), this file proves
(`gauss_potential`): for every `P : Polynomial ℝ` there is `C ≥ 0` such that for `0 < h ≤ 1` and all `y`,

* `|(V h y − (4π² y² − (4π⁴/3) h² y⁴)) F y| ≤ C h⁴ e^{−y²}`, and
* `|(V h y − 4π² y²) F y| ≤ C h² e^{−y²}`.

Route: `potential_taylor` (L3c) gives `|V h y − (4π² y² − (4π⁴/3) h² y⁴)| ≤ (8π⁶/45) h⁴ y⁶`; `y⁶ F y` and `y⁴ F y`
are `polyPhi (X⁶ P) y` and `polyPhi (X⁴ P) y` (`polyPhi_X_pow_mul`), bounded by `polyPhi_abs_le` (L3e2).

What this file does NOT prove: the second differences (L3e3a), the pointwise residual (L3e3c), or anything
about the finite operator `Q_d`; nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- `polyPhi (Xⁿ P) y = yⁿ · polyPhi P y`. -/
theorem polyPhi_X_pow_mul (n : ℕ) (P : Polynomial ℝ) (y : ℝ) :
    polyPhi (Polynomial.X ^ n * P) y = y ^ n * polyPhi P y := by
  simp only [polyPhi, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- `|yⁿ F y| ≤ C e^{−y²}` for `F = polyPhi P`. -/
theorem pow_mul_polyPhi_bound (n : ℕ) (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y ^ n * polyPhi P y| ≤ C * Real.exp (-y ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := polyPhi_abs_le (Polynomial.X ^ n * P)
  refine ⟨C, hC0, fun y => ?_⟩
  have h := hC y
  rwa [polyPhi_X_pow_mul] at h

/-- **L3e3b.** The potential expansion against `polyPhi P`, to order `h⁴` and to order `h²`. -/
theorem gauss_potential (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h y : ℝ, 0 < h → h ≤ 1 →
      |(4 / h ^ 2 * Real.sin (π * h * y) ^ 2
          - (4 * π ^ 2 * y ^ 2 - 4 * π ^ 4 / 3 * h ^ 2 * y ^ 4)) * polyPhi P y|
        ≤ C * h ^ 4 * Real.exp (-y ^ 2) ∧
      |(4 / h ^ 2 * Real.sin (π * h * y) ^ 2 - 4 * π ^ 2 * y ^ 2) * polyPhi P y|
        ≤ C * h ^ 2 * Real.exp (-y ^ 2) := by
  obtain ⟨C6, hC60, hC6⟩ := pow_mul_polyPhi_bound 6 P
  obtain ⟨C4, hC40, hC4⟩ := pow_mul_polyPhi_bound 4 P
  have hk6 : 0 ≤ 8 * π ^ 6 / 45 := by positivity
  have hk4 : 0 ≤ 4 * π ^ 4 / 3 := by positivity
  refine ⟨8 * π ^ 6 / 45 * C6 + 4 * π ^ 4 / 3 * C4,
    add_nonneg (mul_nonneg hk6 hC60) (mul_nonneg hk4 hC40), fun h y hh hh1 => ?_⟩
  have hE : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
  have hpt := potential_taylor hh y
  have h6 := hC6 y
  have h4 := hC4 y
  have hh4 : 0 ≤ h ^ 4 := by positivity
  have hh2 : 0 ≤ h ^ 2 := by positivity
  have h21 : h ^ 2 ≤ 1 := by nlinarith
  have h42 : h ^ 4 ≤ h ^ 2 := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h21)]
  -- the fine bound, with the constant `8π⁶/45 · C6`
  have fine : |(4 / h ^ 2 * Real.sin (π * h * y) ^ 2
      - (4 * π ^ 2 * y ^ 2 - 4 * π ^ 4 / 3 * h ^ 2 * y ^ 4)) * polyPhi P y|
      ≤ 8 * π ^ 6 / 45 * C6 * h ^ 4 * Real.exp (-y ^ 2) := by
    rw [abs_mul]
    calc _ ≤ (8 * π ^ 6 / 45 * h ^ 4 * y ^ 6) * |polyPhi P y| :=
          mul_le_mul_of_nonneg_right hpt (abs_nonneg _)
      _ = 8 * π ^ 6 / 45 * h ^ 4 * |y ^ 6 * polyPhi P y| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 6)]
          ring
      _ ≤ 8 * π ^ 6 / 45 * h ^ 4 * (C6 * Real.exp (-y ^ 2)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 8 * π ^ 6 / 45 * C6 * h ^ 4 * Real.exp (-y ^ 2) := by ring
  have quart : |4 * π ^ 4 / 3 * h ^ 2 * (y ^ 4 * polyPhi P y)|
      ≤ 4 * π ^ 4 / 3 * C4 * h ^ 2 * Real.exp (-y ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π ^ 4 / 3 * h ^ 2)]
    calc 4 * π ^ 4 / 3 * h ^ 2 * |y ^ 4 * polyPhi P y|
        ≤ 4 * π ^ 4 / 3 * h ^ 2 * (C4 * Real.exp (-y ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * π ^ 4 / 3 * C4 * h ^ 2 * Real.exp (-y ^ 2) := by ring
  have m1 : 0 ≤ 8 * π ^ 6 / 45 * C6 * Real.exp (-y ^ 2) := mul_nonneg (mul_nonneg hk6 hC60) hE.le
  have m2 : 0 ≤ 4 * π ^ 4 / 3 * C4 * Real.exp (-y ^ 2) := mul_nonneg (mul_nonneg hk4 hC40) hE.le
  have p1 : 8 * π ^ 6 / 45 * C6 * Real.exp (-y ^ 2) * h ^ 4
      ≤ 8 * π ^ 6 / 45 * C6 * Real.exp (-y ^ 2) * h ^ 2 := mul_le_mul_of_nonneg_left h42 m1
  have p2 : 0 ≤ 4 * π ^ 4 / 3 * C4 * Real.exp (-y ^ 2) * h ^ 4 := mul_nonneg m2 hh4
  refine ⟨?_, ?_⟩
  · calc _ ≤ 8 * π ^ 6 / 45 * C6 * h ^ 4 * Real.exp (-y ^ 2) := fine
      _ ≤ (8 * π ^ 6 / 45 * C6 + 4 * π ^ 4 / 3 * C4) * h ^ 4 * Real.exp (-y ^ 2) := by linarith
  · have e : (4 / h ^ 2 * Real.sin (π * h * y) ^ 2 - 4 * π ^ 2 * y ^ 2) * polyPhi P y =
        (4 / h ^ 2 * Real.sin (π * h * y) ^ 2
          - (4 * π ^ 2 * y ^ 2 - 4 * π ^ 4 / 3 * h ^ 2 * y ^ 4)) * polyPhi P y
        - 4 * π ^ 4 / 3 * h ^ 2 * (y ^ 4 * polyPhi P y) := by ring
    rw [e]
    obtain ⟨f1, f2⟩ := abs_le.mp fine
    obtain ⟨q1, q2⟩ := abs_le.mp quart
    rw [abs_le]
    constructor <;> linarith

end BLT

end

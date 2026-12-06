module

public import BLTAudit.Basic

@[expose] public section

/-!
# Gaussian moments and the orthogonality `⟨φ, ψ⟩ = 0` (roadmap item L2b, Appendix A.2)

For `gauss x = 2^{1/4} e^{−πx²}` of `BLTAudit.Basic` (the paper's `φ`), this file proves
* `gauss_sq`: `gauss x ^ 2 = √2 · e^{−2πx²}`;
* `integral_gauss_sq`: `∫ gauss² = 1`;
* `integral_sq_mul_gauss_sq`: `∫ x² gauss² = 1/(4π)`;
* `integral_four_mul_gauss_sq`: `∫ x⁴ gauss² = 3/(16π²)`;
* `integral_quasi_mul_gauss_sq`: `∫ (π³x⁴/6 − π²x²/4 + π/32) · gauss² = 0`, i.e. `⟨φ, ψ⟩ = 0` for
  `ψ = q φ` with the polynomial `q` of A.2, written out explicitly here (it is the `quasiQ` of L2a,
  whose file is not imported, so that this file does not depend on L2a).

General helpers, for any `b > 0`: the recursion `ioi_moment_step` between the half-line moments
`∫_{x>0} x^{s+2} e^{−bx²}` and `∫_{x>0} x^s e^{−bx²}` (from Mathlib's
`integral_rpow_mul_exp_neg_mul_rpow` and `Real.Gamma_add_one`), the whole-line moments
`∫ x² e^{−bx²} = √(π/b)/(2b)` and `∫ x⁴ e^{−bx²} = 3√(π/b)/(4b²)` (via `integral_comp_abs` and
`integral_gaussian_Ioi`), and `integrable_of_integral_ne_zero`.

NOT proved here: the quasimode identity `(H₀ − 2π) ψ = −(A + π²/2) φ` (L2c), the positivity of
`φ + h² ψ` (L2a), and anything about the discrete operator `Q_d`; so nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

open Real MeasureTheory Set

namespace BLT

/-- A function on `ℝ` with nonzero integral is integrable (otherwise the integral is `0`). -/
lemma integrable_of_integral_ne_zero {f : ℝ → ℝ} (h : ∫ x, f x ≠ 0) : Integrable f := by
  by_contra hf
  exact h (integral_undef hf)

/-- Recursion of the half-line Gaussian moments. -/
lemma ioi_moment_step {b : ℝ} (hb : 0 < b) {s : ℝ} (hs : -1 < s) :
    ∫ x in Ioi (0:ℝ), x ^ (s + 2) * exp (-b * x ^ 2) =
      (s + 1) / (2 * b) * ∫ x in Ioi (0:ℝ), x ^ s * exp (-b * x ^ 2) := by
  have e1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s + 2) (b := b) two_pos
    (by linarith) hb
  have e2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s) (b := b) two_pos hs hb
  simp only [Real.rpow_two] at e1 e2
  rw [e1, e2]
  have hG : Real.Gamma ((s + 2 + 1) / 2) = (s + 1) / 2 * Real.Gamma ((s + 1) / 2) := by
    rw [show (s + 2 + 1) / 2 = (s + 1) / 2 + 1 by ring]
    exact Real.Gamma_add_one (by linarith : (0:ℝ) < (s + 1) / 2).ne'
  have hB : b ^ (-(s + 2 + 1) / 2) = b ^ (-(s + 1) / 2) / b := by
    rw [show -(s + 2 + 1) / 2 = -(s + 1) / 2 - 1 by ring, Real.rpow_sub hb, Real.rpow_one]
  rw [hG, hB]
  ring

lemma ioi_moment_two {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0:ℝ), x ^ (2:ℝ) * exp (-b * x ^ 2) = √(π / b) / (4 * b) := by
  have h := ioi_moment_step hb (s := 0) (by norm_num)
  simp only [zero_add, Real.rpow_zero, one_mul] at h
  rw [h, integral_gaussian_Ioi]
  ring

lemma ioi_moment_four {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0:ℝ), x ^ (4:ℝ) * exp (-b * x ^ 2) = 3 * √(π / b) / (8 * b ^ 2) := by
  have h := ioi_moment_step hb (s := 2) (by norm_num)
  rw [show (2:ℝ) + 2 = 4 by norm_num, show (2:ℝ) + 1 = 3 by norm_num, ioi_moment_two hb] at h
  rw [h]
  ring

lemma abs_rpow_four (x : ℝ) : |x| ^ (4:ℝ) = x ^ 4 := by
  have h : |x| ^ (4:ℝ) = |x| ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast |x| 4
  calc |x| ^ (4:ℝ) = (|x| ^ 2) ^ 2 := by rw [h]; ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x, x ^ 2 * exp (-b * x ^ 2) = √(π / b) / (2 * b) := by
  have h : ∫ x, |x| ^ (2:ℝ) * exp (-b * |x| ^ 2) =
      2 * ∫ x in Ioi (0:ℝ), x ^ (2:ℝ) * exp (-b * x ^ 2) :=
    integral_comp_abs (f := fun y : ℝ => y ^ (2:ℝ) * exp (-b * y ^ 2))
  rw [ioi_moment_two hb] at h
  simp only [Real.rpow_two, sq_abs] at h
  rw [h]
  ring

theorem integral_four_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x, x ^ 4 * exp (-b * x ^ 2) = 3 * √(π / b) / (4 * b ^ 2) := by
  have h : ∫ x, |x| ^ (4:ℝ) * exp (-b * |x| ^ 2) =
      2 * ∫ x in Ioi (0:ℝ), x ^ (4:ℝ) * exp (-b * x ^ 2) :=
    integral_comp_abs (f := fun y : ℝ => y ^ (4:ℝ) * exp (-b * y ^ 2))
  rw [ioi_moment_four hb] at h
  simp only [abs_rpow_four, sq_abs] at h
  rw [h]
  ring

lemma gauss_sq (x : ℝ) : gauss x ^ 2 = √2 * exp (-(2 * π) * x ^ 2) := by
  have h1 : ((2:ℝ) ^ ((1:ℝ) / 4)) ^ 2 = √2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h2 : (exp (-π * x ^ 2)) ^ 2 = exp (-(2 * π) * x ^ 2) := by
    calc (exp (-π * x ^ 2)) ^ 2 = exp (-π * x ^ 2) * exp (-π * x ^ 2) := sq _
      _ = exp (-π * x ^ 2 + -π * x ^ 2) := (Real.exp_add _ _).symm
      _ = exp (-(2 * π) * x ^ 2) := by congr 1; ring
  rw [gauss, mul_pow, h1, h2]

lemma sqrt_two_mul_sqrt_pi_div : √2 * √(π / (2 * π)) = 1 := by
  have hπ : π / (2 * π) = 1 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [hπ, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem integral_gauss_sq : ∫ x, gauss x ^ 2 = 1 := by
  simp_rw [gauss_sq]
  rw [integral_const_mul, integral_gaussian, sqrt_two_mul_sqrt_pi_div]

theorem integral_sq_mul_gauss_sq : ∫ x, x ^ 2 * gauss x ^ 2 = 1 / (4 * π) := by
  have hb : (0:ℝ) < 2 * π := by positivity
  have e : (fun x : ℝ => x ^ 2 * gauss x ^ 2) =
      fun x => √2 * (x ^ 2 * exp (-(2 * π) * x ^ 2)) := by
    funext x
    rw [gauss_sq]
    ring
  rw [e, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb]
  calc √2 * (√(π / (2 * π)) / (2 * (2 * π))) = (√2 * √(π / (2 * π))) / (4 * π) := by ring
    _ = 1 / (4 * π) := by rw [sqrt_two_mul_sqrt_pi_div]

theorem integral_four_mul_gauss_sq : ∫ x, x ^ 4 * gauss x ^ 2 = 3 / (16 * π ^ 2) := by
  have hb : (0:ℝ) < 2 * π := by positivity
  have e : (fun x : ℝ => x ^ 4 * gauss x ^ 2) =
      fun x => √2 * (x ^ 4 * exp (-(2 * π) * x ^ 2)) := by
    funext x
    rw [gauss_sq]
    ring
  rw [e, integral_const_mul, integral_four_mul_exp_neg_mul_sq hb]
  calc √2 * (3 * √(π / (2 * π)) / (4 * (2 * π) ^ 2))
        = 3 * (√2 * √(π / (2 * π))) / (16 * π ^ 2) := by ring
    _ = 3 / (16 * π ^ 2) := by rw [sqrt_two_mul_sqrt_pi_div, mul_one]

/-- `⟨φ, ψ⟩ = 0` for `ψ = q φ`, `q x = π³x⁴/6 − π²x²/4 + π/32` (A.2). -/
theorem integral_quasi_mul_gauss_sq :
    ∫ x, (π ^ 3 * x ^ 4 / 6 - π ^ 2 * x ^ 2 / 4 + π / 32) * gauss x ^ 2 = 0 := by
  have i0 : Integrable (fun x : ℝ => gauss x ^ 2) :=
    integrable_of_integral_ne_zero (by rw [integral_gauss_sq]; norm_num)
  have i2 : Integrable (fun x : ℝ => x ^ 2 * gauss x ^ 2) :=
    integrable_of_integral_ne_zero (by rw [integral_sq_mul_gauss_sq]; positivity)
  have i4 : Integrable (fun x : ℝ => x ^ 4 * gauss x ^ 2) :=
    integrable_of_integral_ne_zero (by rw [integral_four_mul_gauss_sq]; positivity)
  have hA : Integrable (fun x : ℝ => π ^ 3 / 6 * (x ^ 4 * gauss x ^ 2)) := i4.const_mul _
  have hB : Integrable (fun x : ℝ => π ^ 2 / 4 * (x ^ 2 * gauss x ^ 2)) := i2.const_mul _
  have hC : Integrable (fun x : ℝ => π / 32 * gauss x ^ 2) := i0.const_mul _
  have hAB : Integrable (fun x : ℝ =>
      π ^ 3 / 6 * (x ^ 4 * gauss x ^ 2) - π ^ 2 / 4 * (x ^ 2 * gauss x ^ 2)) := hA.sub hB
  have e : (fun x : ℝ => (π ^ 3 * x ^ 4 / 6 - π ^ 2 * x ^ 2 / 4 + π / 32) * gauss x ^ 2) =
      fun x => (π ^ 3 / 6 * (x ^ 4 * gauss x ^ 2) - π ^ 2 / 4 * (x ^ 2 * gauss x ^ 2)) +
        π / 32 * gauss x ^ 2 := by
    funext x
    ring
  rw [e, integral_add hAB hC, integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_four_mul_gauss_sq, integral_sq_mul_gauss_sq, integral_gauss_sq]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring)
    | field_simp

end BLT

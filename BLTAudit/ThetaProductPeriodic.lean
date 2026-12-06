module

public import BLTAudit.ThetaProductZeros

@[expose] public section

/-!
# K2c. The full product has the quasi-periodicity of `θ`, and its zeros

With `ρ = e^{−π}` (`thetaRho`), `thetaHalfProd z = ∏' k, (1 + ρ^{2k+1} e^{2πiz})` (K2a), its shift
identity and zeros (K2b) and `z₀ = zakZeroPt = 1/2 − i/2`, this file defines the full product

  `thetaProd z = thetaHalfProd z * thetaHalfProd (−z)`

(the Jacobi triple product in the variable `z`, without the constant factor) and proves, for all
`z : ℂ`:

* `differentiable_thetaProd`: `thetaProd` is entire;
* `thetaHalfTerm_add_int`, `thetaHalfProd_add_int`, `thetaProd_add_int`, `thetaProd_add_one`:
  `thetaProd (z + n) = thetaProd z` for `n : ℤ`, in particular `thetaProd (z + 1) = thetaProd z`;
* `thetaRho_cast` (`(ρ : ℂ) = exp (−π)`) and `thetaProd_factor`:
  `1 + ρ e^{2πi (−z − i)} = exp (π − 2π i z) · (1 + ρ e^{2πiz})`;
* `thetaProd_add_I`: `thetaProd (z + i) = exp (π − 2π i z) · thetaProd z`, the factor of
  `thetaI_add_I` (K1), from `thetaHalfProd_shift` (K2b) at `z` and at `−z − i`, with no case split;
* `two_mul_zakZeroPt` (`2 z₀ = 1 − i`) and `thetaProd_eq_zero_iff`:
  `thetaProd z = 0 ↔ ∃ m n : ℤ, z = z₀ + m + n i` (K2b for both factors; `−z = z₀ + m − k i`
  is `z = z₀ + (−m − 1) + (k + 1) i`).

What this file does NOT prove: that the zeros of `thetaProd` are simple (K2d), the quotient
`θ / thetaProd` and its periodicity (K2e), the relation `θ = c · thetaProd` and the zeros of `θ`
(K2f, K2), nor [HZ] (K3); the file does not mention `θ` (`thetaI`) at all, only the factor of K1 as
a formula. Hence it proves nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- The full product `thetaHalfProd z * thetaHalfProd (−z)`. -/
def thetaProd (z : ℂ) : ℂ := thetaHalfProd z * thetaHalfProd (-z)

/-- **K2c.** The full product is entire. -/
theorem differentiable_thetaProd : Differentiable ℂ thetaProd := by
  have h := differentiable_thetaHalfProd
  have hn : Differentiable ℂ (fun z : ℂ => thetaHalfProd (-z)) := by
    first
      | exact h.comp differentiable_neg
      | exact h.comp differentiable_id.neg
      | fun_prop
  show Differentiable ℂ (fun z : ℂ => thetaHalfProd z * thetaHalfProd (-z))
  first
    | exact h.mul hn
    | exact h.fun_mul hn
    | fun_prop

/-- The terms of the half product are `1`-periodic in `z`, indeed `ℤ`-periodic. -/
theorem thetaHalfTerm_add_int (k : ℕ) (n : ℤ) (z : ℂ) :
    thetaHalfTerm k (z + n) = thetaHalfTerm k z := by
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (z + n)) =
      Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h : Complex.exp (2 * Real.pi * Complex.I * (z + n)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold thetaHalfTerm
  rw [h]

theorem thetaHalfProd_add_int (n : ℤ) (z : ℂ) : thetaHalfProd (z + n) = thetaHalfProd z := by
  unfold thetaHalfProd
  simp only [thetaHalfTerm_add_int]

/-- **K2c.** `thetaProd (z + n) = thetaProd z` for `n : ℤ`. -/
theorem thetaProd_add_int (n : ℤ) (z : ℂ) : thetaProd (z + n) = thetaProd z := by
  have h1 := thetaHalfProd_add_int n z
  have h2 := thetaHalfProd_add_int (-n) (-z)
  have e : -(z + (n : ℂ)) = -z + ((-n : ℤ) : ℂ) := by
    rw [Int.cast_neg]
    ring
  unfold thetaProd
  rw [e, h1, h2]

/-- **K2c.** `thetaProd (z + 1) = thetaProd z`. -/
theorem thetaProd_add_one (z : ℂ) : thetaProd (z + 1) = thetaProd z := by
  have h := thetaProd_add_int 1 z
  first
    | (rw [Int.cast_one] at h; exact h)
    | simpa using h

/-- `ρ = e^{−π}`, as a complex number. -/
theorem thetaRho_cast : (thetaRho : ℂ) = Complex.exp (-(Real.pi : ℂ)) := by
  unfold thetaRho
  rw [Complex.ofReal_exp, Complex.ofReal_neg]

/-- **K2c.** The factor of the shift at `−z − i`: `1 + ρ e^{2πi (−z − i)}` equals
`exp (π − 2π i z) · (1 + ρ e^{2πiz})`. -/
theorem thetaProd_factor (z : ℂ) :
    1 + (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (-z - Complex.I)) =
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
        (1 + (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [thetaRho_cast]
  have h1 : Complex.exp (-(Real.pi : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (-z - Complex.I)) =
        Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination (-2 * (Real.pi : ℂ)) * Complex.I_sq
  have h2 : Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
      (Complex.exp (-(Real.pi : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * z)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : (Real.pi : ℂ) - 2 * Real.pi * Complex.I * z +
        (-(Real.pi : ℂ) + 2 * Real.pi * Complex.I * z) = 0 := by ring
    rw [h0, Complex.exp_zero]
  linear_combination h1 - h2

/-- **K2c.** `thetaProd (z + i) = exp (π − 2π i z) · thetaProd z`, the factor of `thetaI_add_I`. -/
theorem thetaProd_add_I (z : ℂ) :
    thetaProd (z + Complex.I) =
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * thetaProd z := by
  have hz := thetaHalfProd_shift z
  have hm := thetaHalfProd_shift (-z - Complex.I)
  have e : -z - Complex.I + Complex.I = -z := sub_add_cancel _ _
  rw [e, thetaProd_factor] at hm
  have e2 : -(z + Complex.I) = -z - Complex.I := by ring
  unfold thetaProd
  rw [e2, hm, hz]
  ring

/-- `2 z₀ = 1 − i`. -/
theorem two_mul_zakZeroPt : 2 * zakZeroPt = 1 - Complex.I := by
  unfold zakZeroPt
  push_cast
  ring

/-- **K2c.** The zeros of the full product are exactly the points `z₀ + m + n i`, `m n : ℤ`. -/
theorem thetaProd_eq_zero_iff (z : ℂ) :
    thetaProd z = 0 ↔ ∃ m n : ℤ, z = zakZeroPt + m + n * Complex.I := by
  have h2z := two_mul_zakZeroPt
  unfold thetaProd
  rw [mul_eq_zero, thetaHalfProd_eq_zero_iff, thetaHalfProd_eq_zero_iff]
  constructor
  · rintro (⟨k, m, h⟩ | ⟨k, m, h⟩)
    · refine ⟨m, -(k : ℤ), ?_⟩
      push_cast
      linear_combination h
    · refine ⟨-m - 1, (k : ℤ) + 1, ?_⟩
      push_cast
      linear_combination (-1 : ℂ) * h - h2z
  · rintro ⟨m, n, h⟩
    obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = (k : ℤ) ∨ n = -(k : ℤ) := by
      first
        | exact Int.eq_nat_or_neg n
        | exact ⟨n.natAbs, Int.natAbs_eq n⟩
    · subst hk
      cases k with
      | zero =>
        left
        refine ⟨0, m, ?_⟩
        first
          | (push_cast at h ⊢
             linear_combination h)
          | (simp at h ⊢
             linear_combination h)
      | succ j =>
        right
        refine ⟨j, -m - 1, ?_⟩
        push_cast at h ⊢
        linear_combination (-1 : ℂ) * h - h2z
    · subst hk
      left
      refine ⟨k, m, ?_⟩
      push_cast at h
      linear_combination h

end BLT

end

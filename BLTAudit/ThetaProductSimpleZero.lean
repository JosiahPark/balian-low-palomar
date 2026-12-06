module

public import BLTAudit.ThetaProductPeriodic

@[expose] public section

/-!
# K2d. The zeros of the full product are simple

With `A = thetaHalfProd` (K2a, K2b), `P = thetaProd z = A z * A (−z)` (K2c), `ρ = e^{−π}` and
`z₀ = zakZeroPt`, this file proves:

* `hasDerivAt_entire_add_const`: for an entire `f`, `w ↦ f (w + c)` has derivative `deriv f (z + c)`;
* `thetaHalfTerm_zero`, `thetaRho_mul_exp_zakZeroPt` (`ρ e^{2πi z₀} = −1`);
* `deriv_thetaHalfProd_zakZeroPt`: `A′ (z₀) = −2π i · A (z₀ + i)` (differentiate the shift identity
  of K2b at `z₀`, where `1 + ρ e^{2πi z₀} = 0`);
* `one_add_nat_mul_I_ne_int`: `(1 + k) i ≠ m` for `k : ℕ`, `m : ℤ`, hence
  `thetaHalfProd_zakZeroPt_add_I_ne_zero` (`A (z₀ + i) ≠ 0`) and `thetaHalfProd_neg_zakZeroPt_ne_zero`
  (`A (−z₀) ≠ 0`), by the zeros of K2b;
* `hasDerivAt_thetaProd`, `deriv_thetaProd_zakZeroPt_ne_zero`: `P′ (z₀) = A′ (z₀) A (−z₀) ≠ 0`;
* `deriv_thetaProd_add_int` (`P′ (z + n) = P′ z`) and `deriv_thetaProd_add_I_of_zero` (`P′ (a + i) =
  exp (π − 2π i a) P′ (a)` at a zero `a` of `P`, differentiating `thetaProd_add_I` of K2c), with
  `deriv_thetaProd_add_I_ne_zero_iff`;
* `deriv_thetaProd_ne_zero`: `thetaProd a = 0 → deriv thetaProd a ≠ 0` (induction over the lattice
  `z₀ + ℤ + ℤ i`, with `thetaProd_eq_zero_iff` of K2c).

What this file does NOT prove: the quotient `θ / thetaProd` and its periodicity (K2e), the relation
`θ = c · thetaProd` and the zeros of `θ` (K2f, K2), nor [HZ] (K3); `θ` (`thetaI`) is not mentioned.
Hence it proves nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- For an entire `f`, `w ↦ f (w + c)` has derivative `deriv f (z + c)` at `z`. -/
theorem hasDerivAt_entire_add_const {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z c : ℂ) :
    HasDerivAt (fun w : ℂ => f (w + c)) (deriv f (z + c)) z := by
  have h1 : HasDerivAt f (deriv f (z + c)) (z + c) := (hf (z + c)).hasDerivAt
  first
    | exact HasDerivAt.comp_add_const z c h1
    | (have h2 : HasDerivAt (fun w : ℂ => w + c) 1 z := (hasDerivAt_id' z).add_const c
       have h3 := h1.comp_of_eq z h2 rfl
       rw [mul_one] at h3
       exact h3)

theorem thetaHalfTerm_zero (z : ℂ) :
    thetaHalfTerm 0 z = (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) := by
  first
    | (unfold thetaHalfTerm; push_cast; ring)
    | simp [thetaHalfTerm]

/-- `ρ e^{2πi z₀} = −1`. -/
theorem thetaRho_mul_exp_zakZeroPt :
    (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * zakZeroPt) = -1 := by
  have h := one_add_thetaHalfTerm_zero_zakZeroPt
  rw [thetaHalfTerm_zero] at h
  linear_combination h

/-- **K2d.** `A′ (z₀) = −2π i · A (z₀ + i)`. -/
theorem deriv_thetaHalfProd_zakZeroPt :
    deriv thetaHalfProd zakZeroPt =
      -(2 * Real.pi * Complex.I) * thetaHalfProd (zakZeroPt + Complex.I) := by
  have hlin : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * w)
      (2 * Real.pi * Complex.I * 1) zakZeroPt :=
    (hasDerivAt_id' zakZeroPt).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * w))
      (Complex.exp (2 * Real.pi * Complex.I * zakZeroPt) * (2 * Real.pi * Complex.I * 1))
      zakZeroPt := by
    first
      | exact hlin.cexp
      | exact (Complex.hasDerivAt_exp _).comp zakZeroPt hlin
  have hg : HasDerivAt
      (fun w : ℂ => 1 + (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * w))
      ((thetaRho : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * zakZeroPt) *
        (2 * Real.pi * Complex.I * 1))) zakZeroPt :=
    (hexp.const_mul (thetaRho : ℂ)).const_add 1
  have hh := hasDerivAt_entire_add_const differentiable_thetaHalfProd zakZeroPt Complex.I
  have hprod := hg.mul hh
  have hunique : deriv thetaHalfProd zakZeroPt =
      (thetaRho : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * zakZeroPt) *
          (2 * Real.pi * Complex.I * 1)) * thetaHalfProd (zakZeroPt + Complex.I) +
        (1 + (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * zakZeroPt)) *
          deriv thetaHalfProd (zakZeroPt + Complex.I) :=
    ((differentiable_thetaHalfProd zakZeroPt).hasDerivAt).unique
      (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => thetaHalfProd_shift w))
  rw [hunique]
  linear_combination (2 * Real.pi * Complex.I * thetaHalfProd (zakZeroPt + Complex.I) +
    deriv thetaHalfProd (zakZeroPt + Complex.I)) * thetaRho_mul_exp_zakZeroPt

/-- `(1 + k) i` is never an integer, for `k : ℕ`. -/
theorem one_add_nat_mul_I_ne_int (k : ℕ) (m : ℤ) : (1 + (k : ℂ)) * Complex.I ≠ (m : ℂ) := by
  intro h
  have hsq : -((1 + (k : ℂ)) ^ 2) = (m : ℂ) ^ 2 := by
    linear_combination ((1 + (k : ℂ)) * Complex.I + (m : ℂ)) * h -
      (1 + (k : ℂ)) ^ 2 * Complex.I_sq
  have hz : -((1 + (k : ℤ)) ^ 2) = m ^ 2 := by exact_mod_cast hsq
  have hk0 : (0 : ℤ) ≤ k := by positivity
  nlinarith [sq_nonneg m, mul_nonneg hk0 hk0]

theorem thetaHalfProd_zakZeroPt : thetaHalfProd zakZeroPt = 0 :=
  (thetaHalfProd_eq_zero_iff _).mpr ⟨0, 0, by simp⟩

theorem thetaHalfProd_zakZeroPt_add_I_ne_zero : thetaHalfProd (zakZeroPt + Complex.I) ≠ 0 := by
  intro h
  obtain ⟨k, m, hm⟩ := (thetaHalfProd_eq_zero_iff _).mp h
  exact one_add_nat_mul_I_ne_int k m (by linear_combination hm)

theorem thetaHalfProd_neg_zakZeroPt_ne_zero : thetaHalfProd (-zakZeroPt) ≠ 0 := by
  intro h
  obtain ⟨k, m, hm⟩ := (thetaHalfProd_eq_zero_iff _).mp h
  have h2z := two_mul_zakZeroPt
  exact one_add_nat_mul_I_ne_int k (m + 1) (by push_cast; linear_combination hm + h2z)

/-- `P′ = A′ (z) A (−z) − A (z) A′ (−z)`. -/
theorem hasDerivAt_thetaProd (z : ℂ) :
    HasDerivAt thetaProd (deriv thetaHalfProd z * thetaHalfProd (-z) +
      thetaHalfProd z * (deriv thetaHalfProd (-z) * (-1))) z := by
  have h1 : HasDerivAt thetaHalfProd (deriv thetaHalfProd z) z :=
    (differentiable_thetaHalfProd z).hasDerivAt
  have h2' : HasDerivAt thetaHalfProd (deriv thetaHalfProd (-z)) (-z) :=
    (differentiable_thetaHalfProd (-z)).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => thetaHalfProd (-w)) (deriv thetaHalfProd (-z) * (-1)) z := by
    first
      | exact h2'.comp z (hasDerivAt_neg z)
      | exact h2'.comp z (hasDerivAt_id' z).neg
  first
    | exact h1.mul h2
    | (unfold thetaProd
       exact h1.mul h2)

/-- **K2d.** `P′ (z₀) ≠ 0`. -/
theorem deriv_thetaProd_zakZeroPt_ne_zero : deriv thetaProd zakZeroPt ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hd := (hasDerivAt_thetaProd zakZeroPt).deriv
  have hval : deriv thetaProd zakZeroPt =
      (-(2 * Real.pi * Complex.I) * thetaHalfProd (zakZeroPt + Complex.I)) *
        thetaHalfProd (-zakZeroPt) := by
    rw [hd, thetaHalfProd_zakZeroPt, deriv_thetaHalfProd_zakZeroPt]
    ring
  rw [hval]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hI) thetaHalfProd_zakZeroPt_add_I_ne_zero)
    thetaHalfProd_neg_zakZeroPt_ne_zero

/-- **K2d.** `P′ (z + n) = P′ z` for `n : ℤ`. -/
theorem deriv_thetaProd_add_int (n : ℤ) (z : ℂ) :
    deriv thetaProd (z + n) = deriv thetaProd z := by
  have h := hasDerivAt_entire_add_const differentiable_thetaProd z (n : ℂ)
  have hfun : (fun w : ℂ => thetaProd (w + (n : ℂ))) = thetaProd :=
    funext fun w => thetaProd_add_int n w
  first
    | (rw [hfun] at h
       exact h.deriv.symm)
    | exact h.unique ((differentiable_thetaProd z).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => thetaProd_add_int n w))

/-- **K2d.** At a zero `a` of `P`, `P′ (a + i) = exp (π − 2π i a) · P′ a`. -/
theorem deriv_thetaProd_add_I_of_zero (z : ℂ) (hz : thetaProd z = 0) :
    deriv thetaProd (z + Complex.I) =
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * deriv thetaProd z := by
  have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) - 2 * Real.pi * Complex.I * w)
      (-(2 * Real.pi * Complex.I * 1)) z :=
    ((hasDerivAt_id' z).const_mul (2 * (Real.pi : ℂ) * Complex.I)).const_sub (Real.pi : ℂ)
  have hexp : HasDerivAt
      (fun w : ℂ => Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * w))
      (Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
        -(2 * Real.pi * Complex.I * 1)) z := by
    first
      | exact hlin.cexp
      | exact (Complex.hasDerivAt_exp _).comp z hlin
      | exact HasDerivAt.comp z (Complex.hasDerivAt_exp _) hlin
  have hprod := hexp.mul (differentiable_thetaProd z).hasDerivAt
  have hshift := hasDerivAt_entire_add_const differentiable_thetaProd z Complex.I
  have hfun : (fun w : ℂ => thetaProd (w + Complex.I)) = fun w : ℂ =>
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * w) * thetaProd w :=
    funext fun w => thetaProd_add_I w
  have hval : deriv thetaProd (z + Complex.I) =
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
          -(2 * Real.pi * Complex.I * 1) * thetaProd z +
        Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * deriv thetaProd z := by
    first
      | (rw [hfun] at hshift
         exact hshift.unique hprod)
      | exact hshift.unique (hprod.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => thetaProd_add_I w))
  rw [hval, hz]
  ring

theorem deriv_thetaProd_add_I_ne_zero_iff (z : ℂ) (hz : thetaProd z = 0) :
    deriv thetaProd (z + Complex.I) ≠ 0 ↔ deriv thetaProd z ≠ 0 := by
  rw [deriv_thetaProd_add_I_of_zero z hz]
  constructor
  · intro h h0
    exact h (by rw [h0, mul_zero])
  · intro h h0
    exact h ((mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _))

/-- `P′ (z₀ + n i) ≠ 0` for every `n : ℤ`. -/
theorem deriv_thetaProd_zakZeroPt_add_int_mul_I_ne_zero (n : ℤ) :
    deriv thetaProd (zakZeroPt + (n : ℂ) * Complex.I) ≠ 0 := by
  have hzero : ∀ k : ℤ, thetaProd (zakZeroPt + (k : ℂ) * Complex.I) = 0 := fun k =>
    (thetaProd_eq_zero_iff _).mpr ⟨0, k, by rw [Int.cast_zero]; ring⟩
  refine Int.induction_on n ?_ ?_ ?_
  · have e : zakZeroPt + ((0 : ℤ) : ℂ) * Complex.I = zakZeroPt := by
      rw [Int.cast_zero]
      ring
    show deriv thetaProd (zakZeroPt + ((0 : ℤ) : ℂ) * Complex.I) ≠ 0
    rw [e]
    exact deriv_thetaProd_zakZeroPt_ne_zero
  · intro i ih
    have e : zakZeroPt + ((((i : ℤ) + 1 : ℤ)) : ℂ) * Complex.I =
        (zakZeroPt + ((i : ℤ) : ℂ) * Complex.I) + Complex.I := by
      first
        | (push_cast
           ring1)
        | (simp only [Int.cast_add, Int.cast_one]
           ring1)
    have ih' : deriv thetaProd (zakZeroPt + ((i : ℤ) : ℂ) * Complex.I) ≠ 0 := ih
    show deriv thetaProd (zakZeroPt + ((((i : ℤ) + 1 : ℤ)) : ℂ) * Complex.I) ≠ 0
    rw [e]
    exact (deriv_thetaProd_add_I_ne_zero_iff _ (hzero _)).mpr ih'
  · intro i ih
    have e : zakZeroPt + ((-(i : ℤ) : ℤ) : ℂ) * Complex.I =
        (zakZeroPt + ((-(i : ℤ) - 1 : ℤ) : ℂ) * Complex.I) + Complex.I := by
      first
        | (push_cast
           ring1)
        | (simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
           ring1)
    have ih' : deriv thetaProd (zakZeroPt + ((-(i : ℤ) : ℤ) : ℂ) * Complex.I) ≠ 0 := ih
    rw [e] at ih'
    show deriv thetaProd (zakZeroPt + ((-(i : ℤ) - 1 : ℤ) : ℂ) * Complex.I) ≠ 0
    exact (deriv_thetaProd_add_I_ne_zero_iff _ (hzero _)).mp ih'

/-- **K2d.** The zeros of `thetaProd` are simple: `thetaProd a = 0 → deriv thetaProd a ≠ 0`. -/
theorem deriv_thetaProd_ne_zero (a : ℂ) (ha : thetaProd a = 0) : deriv thetaProd a ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := (thetaProd_eq_zero_iff a).mp ha
  have e : zakZeroPt + (m : ℂ) + (n : ℂ) * Complex.I =
      (zakZeroPt + (n : ℂ) * Complex.I) + (m : ℂ) := by ring
  rw [e, deriv_thetaProd_add_int m]
  exact deriv_thetaProd_zakZeroPt_add_int_mul_I_ne_zero n

end BLT

end

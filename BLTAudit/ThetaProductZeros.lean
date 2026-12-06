module

public import BLTAudit.ThetaProduct
public import BLTAudit.GaussLinearNearZero

@[expose] public section

/-!
# K2b. Shift and zeros of the half product

With `ρ = e^{−π}`, `thetaHalfTerm k z = ρ^{2k+1} e^{2πiz}` and
`thetaHalfProd z = ∏' k, (1 + thetaHalfTerm k z)` (K2a), and `z₀ = zakZeroPt = 1/2 − i/2`, this
file proves:

* `thetaHalfTerm_eq_exp`: `ρ^{2k+1} e^{2πiz} = exp (−π (2k+1) + 2πiz)`;
* `thetaHalfTerm_succ`: `thetaHalfTerm (k + 1) z = thetaHalfTerm k (z + i)`, since
  `e^{2πi (z + i)} = ρ² e^{2πiz}`;
* `thetaHalfProd_shift`: `thetaHalfProd z = (1 + ρ e^{2πiz}) · thetaHalfProd (z + i)` (Mathlib's
  `tprod_eq_zero_mul'`);
* `one_add_thetaHalfTerm_eq_zero_iff`: `1 + ρ^{2k+1} e^{2πiz} = 0 ↔ ∃ m : ℤ, z = z₀ + m − k i`
  (`Complex.exp_eq_exp_iff_exists_int`), and `one_add_thetaHalfTerm_zero_zakZeroPt`;
* `thetaHalfProd_eq_zero_iff`: `thetaHalfProd z = 0 ↔ ∃ k : ℕ, ∃ m : ℤ, z = z₀ + m − k i`
  (`tprod_of_exists_eq_zero` one way, `tprod_one_add_ne_zero_of_summable` the other).

What this file does NOT prove: the full product `thetaHalfProd z * thetaHalfProd (−z)`, its
quasi-periodicity and zeros (K2c), the simplicity of its zeros (K2d), its relation to `θ`
(K2e, K2f), where the zeros of `θ` are (K2) and [HZ] (K3); so nothing toward [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- `ρ^{2k+1} e^{2πiz}` as one exponential. -/
theorem thetaHalfTerm_eq_exp (k : ℕ) (z : ℂ) :
    thetaHalfTerm k z =
      Complex.exp (-(Real.pi * (2 * k + 1)) + 2 * Real.pi * Complex.I * z) := by
  have h1 : ((thetaRho ^ (2 * k + 1) : ℝ) : ℂ) = Complex.exp (-(Real.pi * (2 * k + 1))) := by
    unfold thetaRho
    rw [← Real.exp_nat_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  unfold thetaHalfTerm
  rw [h1, ← Complex.exp_add]

/-- The shift `z ↦ z + i` moves the half product one factor along. -/
theorem thetaHalfTerm_succ (k : ℕ) (z : ℂ) :
    thetaHalfTerm (k + 1) z = thetaHalfTerm k (z + Complex.I) := by
  rw [thetaHalfTerm_eq_exp, thetaHalfTerm_eq_exp]
  congr 1
  push_cast
  linear_combination (-2 * (Real.pi : ℂ)) * Complex.I_sq

/-- **K2b.** `thetaHalfProd z = (1 + ρ e^{2πiz}) · thetaHalfProd (z + i)`. -/
theorem thetaHalfProd_shift (z : ℂ) :
    thetaHalfProd z = (1 + (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) *
      thetaHalfProd (z + Complex.I) := by
  have hf : (fun k : ℕ => 1 + thetaHalfTerm (k + 1) z) =
      fun k : ℕ => 1 + thetaHalfTerm k (z + Complex.I) :=
    funext fun k => by rw [thetaHalfTerm_succ]
  have hm : Multipliable (fun k : ℕ => 1 + thetaHalfTerm (k + 1) z) := by
    rw [hf]
    exact multipliable_thetaHalfProd (z + Complex.I)
  have h0 : thetaHalfTerm 0 z = (thetaRho : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) := by
    first
      | (unfold thetaHalfTerm; push_cast; ring)
      | simp [thetaHalfTerm]
  unfold thetaHalfProd
  rw [tprod_eq_zero_mul' (f := fun k : ℕ => 1 + thetaHalfTerm k z) hm, hf, h0]

/-- **K2b.** The factor `1 + ρ^{2k+1} e^{2πiz}` vanishes exactly at `z₀ + m − k i`, `m ∈ ℤ`. -/
theorem one_add_thetaHalfTerm_eq_zero_iff (k : ℕ) (z : ℂ) :
    1 + thetaHalfTerm k z = 0 ↔ ∃ m : ℤ, z = zakZeroPt + m - k * Complex.I := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have key : 1 + thetaHalfTerm k z = 0 ↔
      Complex.exp (-(Real.pi * (2 * k + 1)) + 2 * Real.pi * Complex.I * z) =
        Complex.exp (Real.pi * Complex.I) := by
    rw [thetaHalfTerm_eq_exp, Complex.exp_pi_mul_I]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  rw [key, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ hI
    unfold zakZeroPt
    push_cast
    linear_combination hn + (Real.pi : ℂ) * (1 + 2 * (k : ℂ)) * Complex.I_sq
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    subst hm
    unfold zakZeroPt
    push_cast
    linear_combination (-((Real.pi : ℂ) * (1 + 2 * (k : ℂ)))) * Complex.I_sq

theorem one_add_thetaHalfTerm_zero_zakZeroPt : 1 + thetaHalfTerm 0 zakZeroPt = 0 :=
  (one_add_thetaHalfTerm_eq_zero_iff 0 zakZeroPt).mpr ⟨0, by simp⟩

/-- **K2b.** The zeros of the half product are the points `z₀ + m − k i`, `k ∈ ℕ`, `m ∈ ℤ`. -/
theorem thetaHalfProd_eq_zero_iff (z : ℂ) :
    thetaHalfProd z = 0 ↔ ∃ k : ℕ, ∃ m : ℤ, z = zakZeroPt + m - k * Complex.I := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    refine tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => thetaHalfTerm k z)
      (fun k hk => ?_) (summable_norm_thetaHalfTerm z) h
    obtain ⟨m, hm⟩ := (one_add_thetaHalfTerm_eq_zero_iff k z).mp hk
    exact hne k m hm
  · rintro ⟨k, m, hm⟩
    unfold thetaHalfProd
    exact tprod_of_exists_eq_zero ⟨k, (one_add_thetaHalfTerm_eq_zero_iff k z).mpr ⟨m, hm⟩⟩

end BLT

end

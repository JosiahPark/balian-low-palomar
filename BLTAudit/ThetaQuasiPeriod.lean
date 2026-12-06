module

public import BLTAudit.Basic
public import BLTAudit.GaussPhaseNearZero

@[expose] public section

/-!
# K1. Quasi-periodicity and logarithmic derivative of `θ`

Notation of H6: `θ z = thetaI z = jacobiTheta₂ z i`. Mathlib's `jacobiTheta₂_add_left` and
`jacobiTheta₂_add_left'` (the latter at `τ = i`, where `−π i (i + 2 z) = π − 2π i z`) give the two
quasi-periods of `θ`; `θ` is entire (`differentiable_thetaI`, H15), so the chain rule transports
them to `deriv θ` and to Mathlib's `logDeriv θ = deriv θ / θ`. Proved here, for all `z : ℂ`:

* `thetaI_add_one`: `θ (z + 1) = θ z`;
* `thetaI_add_I`: `θ (z + i) = exp (π − 2π i z) · θ z`;
* `hasDerivAt_thetaI_add_const`: `w ↦ θ (w + c)` has derivative `deriv θ (z + c)` at `z`;
* `deriv_thetaI_add_one`: `deriv θ (z + 1) = deriv θ z`;
* `deriv_thetaI_add_I`: `deriv θ (z + i) = exp (π − 2π i z) · (deriv θ z − 2π i θ z)`;
* `logDeriv_thetaI_apply` (`logDeriv θ w = deriv θ w / θ w`), and
  `logDeriv_thetaI_add_one`: `logDeriv θ (z + 1) = logDeriv θ z` (no hypothesis is needed);
* `logDeriv_thetaI_add_I`: `logDeriv θ (z + i) = logDeriv θ z − 2π i` when `θ z ≠ 0`;
* `thetaI_add_I_eq_zero_iff`, `thetaI_add_nat`, `thetaI_add_int` (`θ (z + m) = θ z` for `m : ℤ`),
  `thetaI_add_nat_mul_I_eq_zero_iff`, `thetaI_add_int_mul_I_eq_zero_iff`, and
  `thetaI_add_int_eq_zero_iff`: `θ (z + m + n i) = 0 ↔ θ z = 0` for all integers `m n`, so the zero
  set of `θ` is invariant under the lattice `ℤ + ℤ i`.

Conventions: the factor is written `Complex.exp (π − 2 * π * I * z)`; nothing in the paper's
conventions had to be changed, and the statements are exactly those of the roadmap item.

What this file does NOT prove: anything about where the zeros of `θ` are (that `z₀` is the only zero
modulo `ℤ + ℤ i` and that it is simple, item K2), nor [HZ] (`GaussZeroUnique`, item K3); no argument
principle or contour integral of `logDeriv θ` is formed here. Hence it proves nothing toward [HU],
[HL], Theorem 4.1 or Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- `θ` is `1`-periodic. -/
theorem thetaI_add_one (z : ℂ) : thetaI (z + 1) = thetaI z := by
  first
    | exact jacobiTheta₂_add_left z Complex.I
    | exact jacobiTheta₂_add_left (z := z) (τ := Complex.I)
    | (unfold thetaI
       exact jacobiTheta₂_add_left _ _)

/-- **K1.** `θ (z + i) = exp (π − 2π i z) · θ z` (`jacobiTheta₂_add_left'` at `τ = i`). -/
theorem thetaI_add_I (z : ℂ) :
    thetaI (z + Complex.I) =
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * thetaI z := by
  obtain ⟨A, hA, hAB⟩ : ∃ A : ℂ, jacobiTheta₂ (z + Complex.I) Complex.I =
      Complex.exp A * jacobiTheta₂ z Complex.I ∧
        A = (Real.pi : ℂ) - 2 * Real.pi * Complex.I * z := by
    first
      | exact ⟨_, jacobiTheta₂_add_left' z Complex.I,
          by linear_combination (-(Real.pi : ℂ)) * Complex.I_mul_I⟩
      | exact ⟨_, jacobiTheta₂_add_left' z Complex.I,
          by apply Complex.ext <;> simp <;> ring⟩
      | exact ⟨_, jacobiTheta₂_add_left' (z := z) (τ := Complex.I),
          by linear_combination (-(Real.pi : ℂ)) * Complex.I_mul_I⟩
  rw [hAB] at hA
  exact hA

/-- The shifted function `w ↦ θ (w + c)` has derivative `deriv θ (z + c)` at `z`. -/
theorem hasDerivAt_thetaI_add_const (z c : ℂ) :
    HasDerivAt (fun w : ℂ => thetaI (w + c)) (deriv thetaI (z + c)) z := by
  have h1 : HasDerivAt thetaI (deriv thetaI (z + c)) (z + c) :=
    (differentiable_thetaI (z + c)).hasDerivAt
  first
    | exact HasDerivAt.comp_add_const z c h1
    | (have h2 : HasDerivAt (fun w : ℂ => w + c) 1 z := (hasDerivAt_id' z).add_const c
       have h3 := h1.comp_of_eq z h2 rfl
       rw [mul_one] at h3
       exact h3)

/-- **K1.** `deriv θ (z + 1) = deriv θ z`. -/
theorem deriv_thetaI_add_one (z : ℂ) : deriv thetaI (z + 1) = deriv thetaI z := by
  have h := hasDerivAt_thetaI_add_const z 1
  have hfun : (fun w : ℂ => thetaI (w + 1)) = thetaI := funext fun w => thetaI_add_one w
  first
    | (rw [hfun] at h
       exact h.deriv.symm)
    | exact h.unique ((differentiable_thetaI z).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => thetaI_add_one w))

/-- **K1.** `deriv θ (z + i) = exp (π − 2π i z) · (deriv θ z − 2π i θ z)`. -/
theorem deriv_thetaI_add_I (z : ℂ) :
    deriv thetaI (z + Complex.I) =
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
        (deriv thetaI z - 2 * Real.pi * Complex.I * thetaI z) := by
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
  have hprod := hexp.mul (differentiable_thetaI z).hasDerivAt
  have hshift := hasDerivAt_thetaI_add_const z Complex.I
  have hfun : (fun w : ℂ => thetaI (w + Complex.I)) = fun w : ℂ =>
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * w) * thetaI w :=
    funext fun w => thetaI_add_I w
  have hval : deriv thetaI (z + Complex.I) =
      Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
          -(2 * Real.pi * Complex.I * 1) * thetaI z +
        Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * deriv thetaI z := by
    first
      | (rw [hfun] at hshift
         exact hshift.unique hprod)
      | exact hshift.unique (hprod.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => thetaI_add_I w))
      | (rw [hfun] at hshift
         exact hshift.deriv.symm.trans hprod.deriv)
  rw [hval]
  ring

/-- `logDeriv θ w = deriv θ w / θ w` (Mathlib's `logDeriv_apply`). -/
theorem logDeriv_thetaI_apply (w : ℂ) : logDeriv thetaI w = deriv thetaI w / thetaI w := by
  first
    | exact logDeriv_apply thetaI w
    | rfl
    | simp [logDeriv]

/-- **K1.** `logDeriv θ (z + 1) = logDeriv θ z`. -/
theorem logDeriv_thetaI_add_one (z : ℂ) : logDeriv thetaI (z + 1) = logDeriv thetaI z := by
  rw [logDeriv_thetaI_apply, logDeriv_thetaI_apply, deriv_thetaI_add_one, thetaI_add_one]

/-- **K1.** `logDeriv θ (z + i) = logDeriv θ z − 2π i` where `θ z ≠ 0`. -/
theorem logDeriv_thetaI_add_I (z : ℂ) (hz : thetaI z ≠ 0) :
    logDeriv thetaI (z + Complex.I) = logDeriv thetaI z - 2 * Real.pi * Complex.I := by
  have hE : Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [logDeriv_thetaI_apply, logDeriv_thetaI_apply, deriv_thetaI_add_I, thetaI_add_I]
  first
    | (rw [mul_div_mul_left _ _ hE, sub_div, mul_div_assoc, div_self hz, mul_one]
       done)
    | (field_simp
       ring1)
    | (field_simp
       done)

/-- `θ (z + i) = 0 ↔ θ z = 0`: the factor `exp (π − 2π i z)` never vanishes. -/
theorem thetaI_add_I_eq_zero_iff (z : ℂ) : thetaI (z + Complex.I) = 0 ↔ thetaI z = 0 := by
  rw [thetaI_add_I]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
  · intro h
    rw [h, mul_zero]

/-- `θ (z + n) = θ z` for `n : ℕ`. -/
theorem thetaI_add_nat (z : ℂ) (n : ℕ) : thetaI (z + n) = thetaI z := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : z + ((k + 1 : ℕ) : ℂ) = z + (k : ℂ) + 1 := by
      first
        | (push_cast
           ring1)
        | (simp only [Nat.cast_add, Nat.cast_one]
           ring1)
    show thetaI (z + ((k + 1 : ℕ) : ℂ)) = thetaI z
    rw [e, thetaI_add_one, ih]

/-- **K1.** `θ (z + m) = θ z` for `m : ℤ`. -/
theorem thetaI_add_int (z : ℂ) (m : ℤ) : thetaI (z + m) = thetaI z := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n ∨ m = -(n : ℤ) := by
    first
      | exact Int.eq_nat_or_neg m
      | exact ⟨m.natAbs, Int.natAbs_eq m⟩
  rcases hn with rfl | rfl
  · have e : ((n : ℤ) : ℂ) = (n : ℂ) := by
      first
        | exact Int.cast_natCast n
        | norm_cast
        | simp
    rw [e]
    exact thetaI_add_nat z n
  · have e : z + ((-(n : ℤ) : ℤ) : ℂ) + (n : ℂ) = z := by
      first
        | (push_cast
           ring1)
        | (simp only [Int.cast_neg, Int.cast_natCast]
           ring1)
        | simp
    have h := thetaI_add_nat (z + ((-(n : ℤ) : ℤ) : ℂ)) n
    rw [e] at h
    exact h.symm

/-- `θ (z + n i) = 0 ↔ θ z = 0` for `n : ℕ`. -/
theorem thetaI_add_nat_mul_I_eq_zero_iff (z : ℂ) (n : ℕ) :
    thetaI (z + n * Complex.I) = 0 ↔ thetaI z = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : z + ((k + 1 : ℕ) : ℂ) * Complex.I = z + (k : ℂ) * Complex.I + Complex.I := by
      first
        | (push_cast
           ring1)
        | (simp only [Nat.cast_add, Nat.cast_one]
           ring1)
    show thetaI (z + ((k + 1 : ℕ) : ℂ) * Complex.I) = 0 ↔ thetaI z = 0
    rw [e, thetaI_add_I_eq_zero_iff, ih]

/-- `θ (z + n i) = 0 ↔ θ z = 0` for `n : ℤ`. -/
theorem thetaI_add_int_mul_I_eq_zero_iff (z : ℂ) (n : ℤ) :
    thetaI (z + n * Complex.I) = 0 ↔ thetaI z = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k ∨ n = -(k : ℤ) := by
    first
      | exact Int.eq_nat_or_neg n
      | exact ⟨n.natAbs, Int.natAbs_eq n⟩
  rcases hk with rfl | rfl
  · have e : ((k : ℤ) : ℂ) = (k : ℂ) := by
      first
        | exact Int.cast_natCast k
        | norm_cast
        | simp
    rw [e]
    exact thetaI_add_nat_mul_I_eq_zero_iff z k
  · have e : z + ((-(k : ℤ) : ℤ) : ℂ) * Complex.I + (k : ℂ) * Complex.I = z := by
      first
        | (push_cast
           ring1)
        | (simp only [Int.cast_neg, Int.cast_natCast]
           ring1)
        | simp
    have h := thetaI_add_nat_mul_I_eq_zero_iff (z + ((-(k : ℤ) : ℤ) : ℂ) * Complex.I) k
    rw [e] at h
    exact h.symm

/-- **K1.** `θ (z + m + n i) = 0 ↔ θ z = 0` for all integers `m n`. -/
theorem thetaI_add_int_eq_zero_iff (z : ℂ) (m n : ℤ) :
    thetaI (z + m + n * Complex.I) = 0 ↔ thetaI z = 0 := by
  have h := thetaI_add_int_mul_I_eq_zero_iff (z + m) n
  rw [thetaI_add_int z m] at h
  exact h

end BLT

end

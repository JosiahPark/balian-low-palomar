module

public import BLTAudit.Basic

@[expose] public section

/-!
# L4f1: continuum oscillator ground-state factorization

For real C¹ functions of compact support, the continuum oscillator form is
exactly the squared norm of `u' + 2πxu` plus `2π` times the squared L² norm.
The proof integrates the derivative of `x * u(x)^2` over the real line using
Mathlib's `integral_eq_zero_of_hasDerivAt_of_integrable`.

This file does NOT prove the Gaussian Poincaré inequality, the extension to
an H¹ form domain, spectral convergence, the discrete spectral gap, [HA],
[HLζ], Theorem 4.1 or Theorem 1.1. The intended class is real C¹ functions
with compact support, not arbitrary L² functions.
-/

noncomputable section

open MeasureTheory

namespace BLT

/-- The continuum oscillator form in the real compactly supported C¹ class. -/
def oscContinuumForm (u : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, deriv u x ^ 2 + 4 * Real.pi ^ 2 * x ^ 2 * u x ^ 2

/-- Square of a compactly supported real function has compact support. -/
private theorem factorization_square_support (f : ℝ → ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => f x ^ 2) := by
  have h : HasCompactSupport (f * f) := hf.mul_right
  change HasCompactSupport (fun x => f x * f x) at h
  simpa only [pow_two] using h

/-- Ground-state factorization on the real compactly supported C¹ class. -/
theorem osc_continuum_factorization (u : ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    oscContinuumForm u =
      (∫ x : ℝ, (deriv u x + 2 * Real.pi * x * u x) ^ 2) +
        2 * Real.pi * (∫ x : ℝ, u x ^ 2) := by
  let p : ℝ → ℝ := fun x => 2 * Real.pi * x * u x
  let g : ℝ → ℝ := fun x => x * u x ^ 2
  have hU : HasCompactSupport (fun x => u x ^ 2) :=
    factorization_square_support u hs
  have hP : HasCompactSupport p := by
    change HasCompactSupport ((fun x : ℝ => 2 * Real.pi * x) * u)
    exact hs.mul_left
  have hG : HasCompactSupport g := by
    change HasCompactSupport (id * (fun x : ℝ => u x ^ 2))
    exact hU.mul_left
  have hGc : ContDiff ℝ 1 g := by
    dsimp [g]
    fun_prop
  have hPc : Continuous p := by
    dsimp [p]
    fun_prop
  have hDc : Continuous (deriv u) := hu.continuous_deriv_one
  have hD : HasCompactSupport (deriv u) := hs.deriv
  have hGint : Integrable g := hGc.continuous.integrable_of_hasCompactSupport hG
  have hGdint : Integrable (deriv g) :=
    hGc.continuous_deriv_one.integrable_of_hasCompactSupport hG.deriv
  have hzero : (∫ x : ℝ, deriv g x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => (hGc.differentiable one_ne_zero x).hasDerivAt) hGdint hGint
  have hGformula (x : ℝ) :
      deriv g x = u x ^ 2 + 2 * x * u x * deriv u x := by
    have hd : HasDerivAt u (deriv u x) x :=
      (hu.differentiable one_ne_zero x).hasDerivAt
    have h := (hasDerivAt_id' x).mul (hd.pow 2)
    have h' : HasDerivAt g (u x ^ 2 + 2 * x * u x * deriv u x) x := by
      convert h using 1 <;> simp [pow_succ] <;> ring
    exact h'.deriv
  have hUsq : Integrable (fun x : ℝ => u x ^ 2) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport hU
  have hK : Integrable (fun x : ℝ => deriv u x ^ 2 + p x ^ 2) := by
    exact ((hDc.pow 2).integrable_of_hasCompactSupport
      (factorization_square_support (deriv u) hD)).add
      ((hPc.pow 2).integrable_of_hasCompactSupport
        (factorization_square_support p hP))
  have hSum : HasCompactSupport (deriv u + p) := hD.add hP
  have hSq : Integrable (fun x : ℝ => (deriv u x + p x) ^ 2) := by
    exact ((hDc.add hPc).pow 2).integrable_of_hasCompactSupport
      (factorization_square_support (deriv u + p) hSum)
  have hEq :
      (∫ x : ℝ, (deriv u x ^ 2 + p x ^ 2) + 2 * Real.pi * deriv g x) =
        ∫ x : ℝ, (deriv u x + p x) ^ 2 + 2 * Real.pi * u x ^ 2 := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hGformula]
      dsimp [p]
      ring
  rw [integral_add hK (hGdint.const_mul (2 * Real.pi)),
    integral_add hSq (hUsq.const_mul (2 * Real.pi))] at hEq
  simp only [integral_const_mul, hzero, mul_zero, add_zero] at hEq
  unfold oscContinuumForm
  calc
    (∫ x : ℝ, deriv u x ^ 2 + 4 * Real.pi ^ 2 * x ^ 2 * u x ^ 2) =
        ∫ x : ℝ, deriv u x ^ 2 + p x ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp [p]
        ring
    _ = (∫ x : ℝ, (deriv u x + 2 * Real.pi * x * u x) ^ 2) +
          2 * Real.pi * (∫ x : ℝ, u x ^ 2) := hEq

/-- The continuum oscillator lower bound, for the same test-function class. -/
theorem osc_continuum_lower (u : ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    2 * Real.pi * (∫ x : ℝ, u x ^ 2) ≤ oscContinuumForm u := by
  rw [osc_continuum_factorization u hu hs]
  have h : 0 ≤ ∫ x : ℝ, (deriv u x + 2 * Real.pi * x * u x) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  linarith

end BLT

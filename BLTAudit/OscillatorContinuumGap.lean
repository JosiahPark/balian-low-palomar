module

public import BLTAudit.GroundSubstitution
public import BLTAudit.GaussPoincare

@[expose] public section

/-!
# Continuum oscillator lower bounds on the real test class

The oscillator form has lower bound 2π on real compactly supported C¹
functions, improving to 6π for functions orthogonal to the Gaussian.
The limits in L4g are not known to belong to this test class. Extending
these estimates to L² functions with weak derivative and x·u in L²
requires a density or Sobolev argument. The full spectral gap remains open.
-/

open MeasureTheory
namespace BLT

/-- The two oscillator form estimates on real compactly supported C¹ functions. -/
theorem osc_continuum_test_bounds (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) :
    2 * Real.pi * (∫ x, u x ^ 2) ≤ oscContinuumForm u ∧
    ((∫ x, u x * oscPhi x) = 0 →
      6 * Real.pi * (∫ x, u x ^ 2) ≤ oscContinuumForm u) := by
  refine ⟨osc_continuum_lower u hu hs, ?_⟩
  intro horth
  obtain ⟨w, hw, hws, heq⟩ := ground_substitution_converse u hu hs
  have hmean : (∫ x, oscPhi x ^ 2 * w x) = 0 := by
    rw [← ground_substitution_mean]
    simp only [← heq]
    exact horth
  have hp := gauss_poincare w hw hws
  dsimp only at hp
  rw [hmean, zero_div] at hp
  have hnorm (x : ℝ) : oscPhi x ^ 2 * w x ^ 2 = u x ^ 2 := by
    rw [← mul_pow, ← heq]
  simp only [sub_zero, hnorm] at hp
  have henergy := ground_substitution_energy w hw hws
  have hform : oscContinuumForm (fun x => oscPhi x * w x) = oscContinuumForm u :=
    congrArg oscContinuumForm (funext heq).symm
  simp only [hform, ← heq] at henergy
  linarith

end BLT

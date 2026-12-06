module

public import BLTAudit.OscillatorFactorization
public import BLTAudit.OscillatorGaussian

@[expose] public section

/-!
# L4f2: ground-state substitution on real compactly supported C¹ functions

Uses L4f1 and the existing Gaussian derivative from D1. The pointwise
substitution is independent of L4f1; the energy identity uses its full
factorization. Division by the positive Gaussian preserves C¹ regularity
and compact support.
No weighted Poincaré inequality, closure of the form domain, spectral
convergence, [HA], [HLζ], or main theorem is established here.
-/

noncomputable section
open MeasureTheory
namespace BLT

private theorem ground_phi_pos (x : ℝ) : 0 < oscPhi x := by
  unfold oscPhi
  exact Real.exp_pos _

private theorem ground_phi_cd : ContDiff ℝ 1 oscPhi := by
  unfold oscPhi
  fun_prop

/-- Cancellation of the Gaussian derivative in the annihilation operator. -/
theorem ground_substitution_deriv (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (x : ℝ) :
    deriv (fun y => oscPhi y * w y) x +
      2 * Real.pi * x * (oscPhi x * w x) = oscPhi x * deriv w x := by
  have h := (hasDerivAt_oscPhi x).mul ((hw.differentiable one_ne_zero x).hasDerivAt)
  have hd : deriv (fun y => oscPhi y * w y) x =
      oscPhiD x * w x + oscPhi x * deriv w x := h.deriv
  rw [hd]
  unfold oscPhiD
  ring

/-- The transformed energy, using L4f1 for the compactly supported product. -/
theorem ground_substitution_energy (w : ℝ → ℝ)
    (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) :
    oscContinuumForm (fun x => oscPhi x * w x) -
      2 * Real.pi * (∫ x : ℝ, (oscPhi x * w x) ^ 2) =
        ∫ x : ℝ, oscPhi x ^ 2 * deriv w x ^ 2 := by
  have hc : ContDiff ℝ 1 (fun x => oscPhi x * w x) := ground_phi_cd.mul hw
  have hcs : HasCompactSupport (fun x => oscPhi x * w x) := by
    change HasCompactSupport (oscPhi * w)
    exact hs.mul_left
  rw [osc_continuum_factorization _ hc hcs]
  rw [add_sub_cancel_right]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [ground_substitution_deriv w hw]
    ring

/-- The orthogonality condition becomes the Gaussian-weighted mean. -/
theorem ground_substitution_mean (w : ℝ → ℝ) :
    (∫ x : ℝ, (oscPhi x * w x) * oscPhi x) =
      ∫ x : ℝ, oscPhi x ^ 2 * w x := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

/-- Division by the Gaussian is legitimate in the same test class. -/
theorem ground_substitution_converse (u : ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      ∀ x, u x = oscPhi x * w x := by
  refine ⟨fun x => u x / oscPhi x, ?_, ?_, ?_⟩
  · exact hu.div ground_phi_cd (fun x => (ground_phi_pos x).ne')
  · have h : HasCompactSupport (u * (fun x => (oscPhi x)⁻¹)) := hs.mul_right
    change HasCompactSupport (fun x => u x * (oscPhi x)⁻¹) at h
    simpa only [div_eq_mul_inv] using h
  · intro x
    field_simp [(ground_phi_pos x).ne']

end BLT

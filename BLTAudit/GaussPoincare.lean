module

public import BLTAudit.OscillatorGaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted centering for the Gaussian Poincaré inequality

On real compactly supported C¹ functions, the Gaussian-weighted variance
is bounded by the weighted derivative energy divided by 4π. The proof
centers first at zero and integrates the interval derivative estimate
against the Gaussian using integration by parts. Extension to the
limiting form domain and the spectral gap remain open.
-/

open MeasureTheory
namespace BLT

/-- A positive-mass weight has least squared deviation at its weighted mean. -/
theorem weighted_mean_minimizes_sq (g w : ℝ → ℝ)
    (hg : Integrable g) (hgw : Integrable (fun x => g x * w x))
    (hgw2 : Integrable (fun x => g x * w x ^ 2)) (hmass : 0 < ∫ x, g x) (c : ℝ) :
    (∫ x, g x * (w x - (∫ y, g y * w y) / (∫ y, g y)) ^ 2) ≤
      ∫ x, g x * (w x - c) ^ 2 := by
  have expand (a : ℝ) :
      (∫ x, g x * (w x - a) ^ 2) =
        (∫ x, g x * w x ^ 2) - (2*a) * (∫ x, g x * w x) + a^2 * (∫ x, g x) := by
    have hfun : (fun x => g x * (w x - a)^2) =
        fun x => (g x * w x^2 - (2*a)*(g x*w x)) + a^2*g x := by
      funext x; ring
    have hi : Integrable (fun x => g x * w x^2 - (2*a)*(g x*w x)) := hgw2.sub (hgw.const_mul _)
    rw [hfun, integral_add hi (hg.const_mul (a^2)),
      integral_sub hgw2 (hgw.const_mul (2*a))]
    simp only [integral_const_mul]
  rw [expand, expand]
  let G := ∫ x, g x
  let W := ∫ x, g x * w x
  let m := W / G
  change _ - (2*m)*W + m^2*G ≤ _ - (2*c)*W + c^2*G
  have hm : m * G = W := div_mul_cancel₀ W hmass.ne'
  rw [← hm]
  nlinarith [mul_nonneg hmass.le (sq_nonneg (m-c))]

/-- The squared change across an interval is bounded by its length times
the derivative energy. This includes both orientations of the interval. -/
theorem sq_sub_le_interval_deriv_energy (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (a b : ℝ) :
    (w b - w a)^2 ≤ (b-a) * ∫ x in a..b, (deriv w x)^2 := by
  have ordered (a b : ℝ) (hab : a < b) :
      (w b - w a)^2 ≤ (b-a) * ∫ x in a..b, (deriv w x)^2 := by
    let c := (w b - w a) / (b-a)
    have hc : c * (b-a) = w b - w a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    have hd := hw.continuous_deriv_one
    have hD := intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hw.differentiable one_ne_zero x) (hd.intervalIntegrable a b)
    have h := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => (deriv w x - c)^2)
      hab.le (fun x _ => sq_nonneg _)
    have expand (x : ℝ) : (deriv w x - c)^2 =
        ((deriv w x)^2 - (2*c)*deriv w x) + c^2 := by ring
    simp_rw [expand] at h
    have isq : IntervalIntegrable (fun x => deriv w x ^ 2) volume a b :=
      (hd.pow 2).intervalIntegrable _ _
    have imul : IntervalIntegrable (fun x => (2*c)*deriv w x) volume a b :=
      (continuous_const.mul hd).intervalIntegrable _ _
    have isub : IntervalIntegrable (fun x => deriv w x ^ 2 - (2*c)*deriv w x) volume a b :=
      isq.sub imul
    rw [intervalIntegral.integral_add isub (intervalIntegrable_const (c := c^2)),
        intervalIntegral.integral_sub isq imul,
        intervalIntegral.integral_const_mul, hD, intervalIntegral.integral_const,
        smul_eq_mul, ← hc] at h
    rw [← hc]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) h]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact ordered a b hab
  · simp
  · have h := ordered b a hba
    rw [intervalIntegral.integral_symm a b] at h
    nlinarith only [h]

private theorem poincare_sq_support (v : ℝ → ℝ) (h : HasCompactSupport v) :
      HasCompactSupport (fun x => v x ^ 2) := by
    have h' : HasCompactSupport (v*v) := h.mul_right
    change HasCompactSupport (fun x => v x * v x) at h'
    simpa only [pow_two] using h'

private theorem poincare_primitive (D : ℝ → ℝ) (Dc : Continuous D) (Ds : HasCompactSupport D) :
    let g := fun x : ℝ => Real.exp (-(2 * Real.pi) * x^2)
    let F := fun x : ℝ => ∫ y in 0..x, D y
    Integrable (fun x => (x*g x)*F x) ∧
      (∫ x, g x * D x) = (4*Real.pi) * ∫ x, (x*g x)*F x := by
  let g : ℝ → ℝ := fun x => Real.exp (-(2 * Real.pi) * x^2)
  let F : ℝ → ℝ := fun x => ∫ y in 0..x, D y
  have hp : 0 < 2 * Real.pi := by positivity
  have hg : Integrable g := integrable_exp_neg_mul_sq hp
  have gc : Continuous g := by dsimp [g]; fun_prop
  have Di : Integrable D := Dc.integrable_of_hasCompactSupport Ds
  have Fd (x : ℝ) : HasDerivAt F (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (Dc.intervalIntegrable _ _)
      Dc.aestronglyMeasurable.stronglyMeasurableAtFilter Dc.continuousAt
  have Fc : Continuous F := continuous_iff_continuousAt.mpr fun x => (Fd x).continuousAt
  have Fb : ∀ᵐ x, ‖F x‖ ≤ ∫ y, ‖D y‖ := Filter.Eventually.of_forall fun x =>
    (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := D) (a := 0) (b := x) (μ := volume)).trans
      (setIntegral_le_integral Di.norm (Filter.Eventually.of_forall fun y => norm_nonneg _))
  have gx : Integrable (fun x => x * g x) := integrable_mul_exp_neg_mul_sq hp
  have J := gx.mul_bdd Fc.aestronglyMeasurable Fb
  have gd (x : ℝ) : HasDerivAt g (-(4*Real.pi) * (x*g x)) x := by
    have h := (((hasDerivAt_id' x).pow 2).const_mul (-(2*Real.pi))).exp
    apply h.congr_deriv
    dsimp [g]
    ring
  have gdint : Integrable (g * D) :=
    (gc.mul Dc).integrable_of_hasCompactSupport Ds.mul_left
  have byparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (v := F) (fun x _ => gd x) (fun x _ => Fd x) gdint
    (show Integrable ((fun x => -(4*Real.pi) * (x*g x)) * F) by
      simpa only [Pi.mul_def, mul_assoc] using J.const_mul (-(4*Real.pi)))
    (hg.mul_bdd Fc.aestronglyMeasurable Fb)
  have hid : (∫ x, g x * D x) = (4*Real.pi) * ∫ x, (x*g x)*F x := by
    simpa only [mul_assoc, integral_const_mul, neg_mul, integral_neg, neg_neg] using byparts
  exact ⟨J, hid⟩

private theorem poincare_anchored (g w : ℝ → ℝ) (hw : ContDiff ℝ 1 w)
    (gpos : ∀ x, 0 ≤ g x) (F : ℝ → ℝ)
    (hf : ∀ x, F x = ∫ y in 0..x, (deriv w y)^2)
    (J : Integrable (fun x => (x*g x)*F x)) :
    (∫ x, g x * (w x - w 0)^2) ≤ ∫ x, (x*g x)*F x := by
  have point (x : ℝ) : g x * (w x - w 0)^2 ≤ (x*g x)*F x := by
    have h : (w x - w 0)^2 ≤ x * F x := by
      rw [hf]
      simpa only [sub_zero] using sq_sub_le_interval_deriv_energy w hw 0 x
    calc
      _ ≤ g x * (x * F x) := mul_le_mul_of_nonneg_left h (gpos x)
      _ = _ := by ring
  exact integral_mono_of_nonneg (f := fun x => g x * (w x - w 0)^2)
    (Filter.Eventually.of_forall fun x => mul_nonneg (gpos x) (sq_nonneg _)) J
    (Filter.Eventually.of_forall point)

private theorem poincare_weighted_integrable (g v : ℝ → ℝ) (hg : Continuous g)
    (hv : Continuous v) (hs : HasCompactSupport v) : Integrable (fun x => g x * v x) := by
  change Integrable (g * v)
  exact (hg.mul hv).integrable_of_hasCompactSupport hs.mul_left

private theorem poincare_combine (g w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (hg : Integrable g) (hmass : 0 < ∫ x, g x) (gc : Continuous g) (gpos : ∀ x, 0 ≤ g x)
    (hp : let D := fun x => deriv w x ^ 2
          let F := fun x : ℝ => ∫ y in 0..x, D y
          Integrable (fun x => (x*g x)*F x) ∧
            (∫ x, g x*D x) = (4*Real.pi) * ∫ x, (x*g x)*F x) :
    4*Real.pi*(∫ x, g x * (w x - (∫ y, g y*w y)/(∫ y, g y))^2) ≤
      ∫ x, g x * deriv w x^2 := by
  let D : ℝ → ℝ := fun x => deriv w x ^ 2
  let F : ℝ → ℝ := fun x => ∫ y in 0..x, D y
  rcases hp with ⟨J, hid⟩
  change Integrable (fun x => (x*g x)*F x) at J
  change (∫ x, g x * D x) = (4*Real.pi) * ∫ x, (x*g x)*F x at hid
  have hcmp := poincare_anchored g w hw gpos F (fun _ => rfl) J
  have hiw := poincare_weighted_integrable g w gc hw.continuous hs
  have hiw2 := poincare_weighted_integrable g (fun x => w x^2) gc (hw.continuous.pow 2)
    (poincare_sq_support w hs)
  have hcenter := weighted_mean_minimizes_sq g w hg hiw hiw2 hmass (w 0)
  change 4*Real.pi*(∫ x, g x * (w x - (∫ y, g y*w y)/(∫ y, g y))^2) ≤ ∫ x, g x * D x
  rw [hid]
  exact mul_le_mul_of_nonneg_left (le_trans hcenter hcmp)
    (mul_nonneg (by norm_num) Real.pi_pos.le)

/-- Sharp one-dimensional Gaussian Poincaré inequality on the real compactly
supported C¹ test class, in the oscillator normalization. -/
theorem gauss_poincare (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) :
    let g := fun x => oscPhi x ^ 2
    let m := (∫ x, g x * w x) / (∫ x, g x)
    4 * Real.pi * (∫ x, g x * (w x - m)^2) ≤ ∫ x, g x * (deriv w x)^2 := by
  let g : ℝ → ℝ := fun x => Real.exp (-(2 * Real.pi) * x^2)
  have hphi (x : ℝ) : oscPhi x ^ 2 = g x := by
    rw [oscPhi, pow_two, ← Real.exp_add]
    change Real.exp _ = Real.exp _
    congr 1
    ring
  dsimp only
  simp_rw [hphi]
  have hp : 0 < 2 * Real.pi := by positivity
  have hg : Integrable g := integrable_exp_neg_mul_sq hp
  have hmass : 0 < ∫ x, g x := by
    change 0 < ∫ x : ℝ, Real.exp (-(2 * Real.pi) * x^2)
    rw [integral_gaussian]
    positivity
  have gc : Continuous g := by dsimp [g]; fun_prop
  have gpos (x : ℝ) : 0 ≤ g x := (Real.exp_pos _).le
  let D : ℝ → ℝ := fun x => deriv w x ^ 2
  let F : ℝ → ℝ := fun x => ∫ y in 0..x, D y
  have Dc : Continuous D := hw.continuous_deriv_one.pow 2
  have Ds : HasCompactSupport D := poincare_sq_support _ hs.deriv
  exact poincare_combine g w hw hs hg hmass gc gpos (poincare_primitive D Dc Ds)

end BLT

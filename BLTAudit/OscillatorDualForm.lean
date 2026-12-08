module

public import BLTAudit.OscillatorStepInner
public import BLTAudit.OscillatorTestLimits

@[expose] public section

/-!
# L4g3c1. The form as an integral, and its dual bound at fixed `d`

With the periodic step function `S = oscPhysicalStep b`, `h = 1/d` and the step amplitude
`s_d (x) = 2 d sin (π ⌊x d⌋ / d²)`:
- `oscForm d b = ∫_{[−d/2, d/2]} (d² ‖S (x) − S (x + h)‖² + s_d (x)² ‖S (x)‖²)` (`oscForm_eq_integral`), by the cell
  count of L4g3b (`stepInner_integral_period`) and `sin² (π k / d²) = sin² (π (k mod d²) / d²)`;
- for continuous `φ, ψ` that vanish off `[−M, M]` with `M + 1 < d/2` (`osc_dual_bound`),
  `−2 Re ∫ conj (oscCenteredStep b) · d (φ (x) − φ (x − h)) − ∫ ‖φ‖² + 2 Re ∫ conj (oscCenteredStep b) · s_d ψ − ∫ ‖ψ‖²
  ≤ oscForm d b`.
  The kinetic term is moved by the translation `x ↦ x + h` onto `d (conj C (x) − conj C (x + h))`, and then
  `−2 Re (z w) − ‖w‖² ≤ ‖z‖²` and `2 Re (conj z · w) − ‖w‖² ≤ ‖z‖²` hold pointwise; on `[−M, M]` the centred and
  periodic step functions agree at `x` and `x + h`, and off `[−M, M]` both test functions vanish.
-/

open MeasureTheory Filter Topology
open scoped Real

namespace BLT

/-- `sin² (π k / d²)` depends only on the residue of `k` modulo `d²`. -/
theorem dualForm_sin_sq_floor {d : ℕ} [NeZero (d * d)] (hd : 0 < d) (k : ℤ) :
    Real.sin (π * (k : ℝ) / (d : ℝ) ^ 2) ^ 2 =
      Real.sin (π * (((k : ZMod (d * d)).val : ℕ) : ℝ) / (d : ℝ) ^ 2) ^ 2 := by
  have hD : ((d * d : ℕ) : ℝ) = (d : ℝ) ^ 2 := by push_cast; ring
  have hv : (((k : ZMod (d * d)).val : ℕ) : ℤ) = k % ((d * d : ℕ) : ℤ) := ZMod.val_intCast k
  have h1 : k % ((d * d : ℕ) : ℤ) + ((d * d : ℕ) : ℤ) * (k / ((d * d : ℕ) : ℤ)) = k :=
    Int.emod_add_mul_ediv k _
  have hsplit : (k : ℝ) = (((k : ZMod (d * d)).val : ℕ) : ℝ) +
      (d : ℝ) ^ 2 * ((k / ((d * d : ℕ) : ℤ) : ℤ) : ℝ) := by
    have h2 : ((((k : ZMod (d * d)).val : ℕ) : ℤ) : ℝ) = (((k : ZMod (d * d)).val : ℕ) : ℝ) :=
      Int.cast_natCast _
    rw [← h2, hv, ← hD]
    have h3 := congrArg (fun z : ℤ => (z : ℝ)) h1
    push_cast at h3 ⊢
    linarith
  have hpos : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have harg : π * (k : ℝ) / (d : ℝ) ^ 2 =
      π * (((k : ZMod (d * d)).val : ℕ) : ℝ) / (d : ℝ) ^ 2 +
        ((k / ((d * d : ℕ) : ℤ) : ℤ) : ℝ) * π := by
    rw [hsplit]
    first
      | (field_simp [hpos.ne']; ring)
      | field_simp [hpos.ne']
  rw [harg, Real.sin_add_int_mul_pi, mul_pow]
  have hsq : ((-1 : ℝ) ^ (k / ((d * d : ℕ) : ℤ))) ^ 2 = 1 := by
    rw [← sq_abs, abs_neg_one_zpow, one_pow]
  rw [hsq, one_mul]

/-- **L4g3c1, the form as an integral.**
`oscForm d b = ∫_{[−d/2, d/2]} (d² ‖S (x) − S (x + 1/d)‖² + s_d (x)² ‖S (x)‖²)`. -/
theorem oscForm_eq_integral {d : ℕ} [NeZero (d * d)] (hd : 0 < d) (b : ZMod (d * d) → ℂ) :
    oscForm d b = ∫ x in (-(d : ℝ) / 2)..((d : ℝ) / 2),
      ((d : ℝ) ^ 2 * ‖oscPhysicalStep b x - oscPhysicalStep b (x + 1 / d)‖ ^ 2 +
        oscStepAmp d x ^ 2 * ‖oscPhysicalStep b x‖ ^ 2) := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let G : ZMod (d * d) → ℝ := fun j => (d : ℝ) ^ 2 * ‖b j - b (j + 1)‖ ^ 2 +
    4 * (d : ℝ) ^ 2 * Real.sin (π * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 * ‖b j‖ ^ 2
  have hpt : ∀ x : ℝ, (d : ℝ) ^ 2 * ‖oscPhysicalStep b x - oscPhysicalStep b (x + 1 / d)‖ ^ 2 +
      oscStepAmp d x ^ 2 * ‖oscPhysicalStep b x‖ ^ 2 =
        G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d)) := by
    intro x
    have hshift : ⌊(x + 1 / (d : ℝ)) * d⌋ = ⌊x * (d : ℝ)⌋ + 1 := by
      rw [show (x + 1 / (d : ℝ)) * d = x * d + 1 by rw [add_mul, one_div_mul_cancel hp.ne']]
      exact Int.floor_add_one _
    have hamp : oscStepAmp d x ^ 2 = 4 * (d : ℝ) ^ 2 *
        Real.sin (π * ((((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d)).val : ℕ) : ℝ) / (d : ℝ) ^ 2) ^ 2 := by
      unfold oscStepAmp
      rw [mul_pow, dualForm_sin_sq_floor hd]
      ring
    simp only [G, oscPhysicalStep, hshift, Int.cast_add, Int.cast_one, hamp]
  rw [intervalIntegral.integral_congr (g := fun x => G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d)))
    (fun x _ => hpt x), stepInner_integral_period hd G, smul_eq_mul]
  first
    | rfl
    | simp only [oscForm, G]

/-- `−2 Re (z w) − ‖w‖² ≤ ‖z‖²`. -/
theorem dualForm_neg_re_mul_le (z w : ℂ) : -2 * (z * w).re - ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re]
  nlinarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im - w.im)]

/-- `2 Re (conj z · w) − ‖w‖² ≤ ‖z‖²`. -/
theorem dualForm_re_conj_mul_le (z w : ℂ) :
    2 * (starRingEnd ℂ z * w).re - ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

/-- A continuous function that vanishes off `[−M, M]` has compact support. -/
theorem dualForm_hasCompactSupport {f : ℝ → ℂ} {M : ℝ} (hf : ∀ x, M < |x| → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M))
    (fun x hx => hf x (lt_of_not_ge (fun h' => hx (abs_le.mp h'))))

/-- The squared norm of a continuous function with compact support is integrable. -/
theorem dualForm_integrable_norm_sq {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖ ^ 2) volume :=
  Continuous.integrable_of_hasCompactSupport (f := fun x => ‖f x‖ ^ 2) (by fun_prop)
    (hfs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))

/-- **L4g3c1, the dual bound at fixed `d`.** For continuous `φ, ψ` vanishing off `[−M, M]` with
`M + 1 < d/2`:
`−2 Re ∫ conj (C) · d (φ (x) − φ (x − 1/d)) − ∫ ‖φ‖² + 2 Re ∫ conj (C) · s_d ψ − ∫ ‖ψ‖² ≤ oscForm d b`,
with `C = oscCenteredStep b`. -/
theorem osc_dual_bound {d : ℕ} [NeZero (d * d)] (hd : 0 < d) (b : ZMod (d * d) → ℂ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) {M : ℝ}
    (hφM : ∀ x, M < |x| → φ x = 0) (hψM : ∀ x, M < |x| → ψ x = 0) (hMd : M + 1 < (d : ℝ) / 2) :
    -2 * (∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * (φ x - φ (x - 1 / d)))).re
      - (∫ x, ‖φ x‖ ^ 2)
      + 2 * (∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re
      - (∫ x, ‖ψ x‖ ^ 2) ≤ oscForm d b := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set h : ℝ := 1 / (d : ℝ) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [hh, div_le_one hp]; exact hd1
  -- supports and `L²` memberships
  have hφs : HasCompactSupport φ := dualForm_hasCompactSupport hφM
  have hψs : HasCompactSupport ψ := dualForm_hasCompactSupport hψM
  have hφhM : ∀ x, M + 1 < |x| → φ (x - h) = 0 := by
    intro x hx
    refine hφM _ ?_
    have : |x| ≤ |x - h| + |h| := by
      calc |x| = |(x - h) + h| := by congr 1; ring
        _ ≤ |x - h| + |h| := abs_add_le _ _
    rw [abs_of_pos hh0] at this
    linarith
  have hφh : Continuous (fun x => φ (x - h)) := hφ.comp (continuous_id.sub continuous_const)
  have hφhs : HasCompactSupport (fun x => φ (x - h)) := dualForm_hasCompactSupport hφhM
  have hCL2 : MemLp (oscCenteredStep b) 2 volume := osc_centered_step_memLp b
  have hφL2 : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hφs
  have hφhL2 : MemLp (fun x => φ (x - h)) 2 volume := hφh.memLp_of_hasCompactSupport hφhs
  have hψL2 : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hψs
  have hChL2 : MemLp (fun x => oscCenteredStep b (x + h)) 2 volume :=
    hCL2.comp_measurePreserving (measurePreserving_add_right volume h)
  have hsψL2 : MemLp (fun x => (oscStepAmp d x : ℂ) * ψ x) 2 volume := by
    refine (hψL2.norm.const_mul (2 * d)).mono'
      ((Complex.measurable_ofReal.comp (measurable_oscStepAmp d)).aestronglyMeasurable.mul
        hψL2.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_oscStepAmp_le d x) (norm_nonneg _)
  have hφ2 := dualForm_integrable_norm_sq hφ hφs
  have hψ2 := dualForm_integrable_norm_sq hψ hψs
  -- the translation `x ↦ x + h` moves the difference onto the step function
  set A : ℝ → ℂ := fun x => (d : ℂ) *
    (starRingEnd ℂ (oscCenteredStep b x) - starRingEnd ℂ (oscCenteredStep b (x + h))) with hA
  have hF1 : Integrable (fun x => starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * φ x)) volume :=
    integrable_conj_mul_of_memLp hCL2 (hφL2.const_mul _)
  have hF2 : Integrable
      (fun x => starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * φ (x - h))) volume :=
    integrable_conj_mul_of_memLp hCL2 (hφhL2.const_mul _)
  have hF2' : Integrable
      (fun x => starRingEnd ℂ (oscCenteredStep b (x + h)) * ((d : ℂ) * φ x)) volume := by
    have := hF2.comp_add_right h
    simp only [add_sub_cancel_right] at this
    exact this
  have htrans : ∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * (φ x - φ (x - h))) =
      ∫ x, A x * φ x := by
    have e1 : (fun x => starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * (φ x - φ (x - h)))) =
        fun x => starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * φ x) -
          starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * φ (x - h)) := by
      funext x
      ring
    have e2 : (fun x => A x * φ x) =
        fun x => starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * φ x) -
          starRingEnd ℂ (oscCenteredStep b (x + h)) * ((d : ℂ) * φ x) := by
      funext x
      simp only [hA]
      ring
    have e3 : ∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * φ (x - h)) =
        ∫ x, starRingEnd ℂ (oscCenteredStep b (x + h)) * ((d : ℂ) * φ x) := by
      have := integral_add_right_eq_self (μ := volume)
        (fun x => starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * φ (x - h))) h
      simp only [add_sub_cancel_right] at this
      exact this.symm
    rw [e1, e2, integral_sub hF1 hF2, integral_sub hF1 hF2', e3]
  -- integrability of the pieces
  have hAφ : Integrable (fun x => A x * φ x) volume := by
    have e : (fun x => A x * φ x) =
        fun x => (d : ℂ) * (starRingEnd ℂ (oscCenteredStep b x) * φ x) -
          (d : ℂ) * (starRingEnd ℂ (oscCenteredStep b (x + h)) * φ x) := by
      funext x
      simp only [hA]
      ring
    rw [e]
    exact ((integrable_conj_mul_of_memLp hCL2 hφL2).const_mul _).sub
      ((integrable_conj_mul_of_memLp hChL2 hφL2).const_mul _)
  have hCsψ : Integrable
      (fun x => starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)) volume :=
    integrable_conj_mul_of_memLp hCL2 hsψL2
  have ire1 : Integrable (fun x => (A x * φ x).re) volume := hAφ.re
  have ire2 : Integrable
      (fun x => (starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re) volume :=
    hCsψ.re
  have hre1 : ∫ x, (A x * φ x).re = (∫ x, A x * φ x).re := by
    first
      | exact integral_re hAφ
      | simpa using integral_re hAφ
  have hre2 : ∫ x, (starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re =
      (∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re := by
    first
      | exact integral_re hCsψ
      | simpa using integral_re hCsψ
  have i1 : Integrable (fun x => -2 * (A x * φ x).re) volume := ire1.const_mul (-2)
  have i2 : Integrable (fun x => -2 * (A x * φ x).re - ‖φ x‖ ^ 2) volume := i1.sub hφ2
  have i3 : Integrable (fun x => 2 *
      (starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re) volume :=
    ire2.const_mul 2
  have i4 : Integrable (fun x => -2 * (A x * φ x).re - ‖φ x‖ ^ 2 +
      2 * (starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re) volume :=
    i2.add i3
  have i5 : Integrable (fun x => -2 * (A x * φ x).re - ‖φ x‖ ^ 2 +
      2 * (starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re -
        ‖ψ x‖ ^ 2) volume :=
    i4.sub hψ2
  -- the left side as one integral
  have hPeq : ∫ x, (-2 * (A x * φ x).re - ‖φ x‖ ^ 2 +
      2 * (starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re - ‖ψ x‖ ^ 2) =
      -2 * (∫ x, A x * φ x).re - (∫ x, ‖φ x‖ ^ 2) +
        2 * (∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re -
          (∫ x, ‖ψ x‖ ^ 2) := by
    rw [integral_sub i4 hψ2, integral_add i2 i3, integral_sub i1 hφ2, integral_const_mul,
      integral_const_mul, hre1, hre2]
  -- the right side: the form integrand on the centred period
  let q : ℝ → ℝ := fun x => (d : ℝ) ^ 2 *
    ‖oscPhysicalStep b x - oscPhysicalStep b (x + h)‖ ^ 2 +
      oscStepAmp d x ^ 2 * ‖oscPhysicalStep b x‖ ^ 2
  have hq0 : ∀ x, 0 ≤ q x := fun x => by simp only [q]; positivity
  have hSmeas : Measurable (oscPhysicalStep b) :=
    (measurable_of_countable (fun j : ℤ => b (j : ZMod (d * d)))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const (d : ℝ)))
  have hqmeas : Measurable q := by
    have hSh : Measurable (fun x => oscPhysicalStep b (x + h)) :=
      hSmeas.comp (measurable_id.add_const h)
    first
      | exact (measurable_const.mul ((hSmeas.sub hSh).norm.pow_const 2)).add
          (((measurable_oscStepAmp d).pow_const 2).mul (hSmeas.norm.pow_const 2))
      | (simp only [q]; fun_prop)
  have hB : ∀ y, ‖oscPhysicalStep b y‖ ≤ ∑ j, ‖b j‖ := fun y =>
    Finset.single_le_sum (fun i _ => norm_nonneg (b i)) (Finset.mem_univ _)
  have hqle : ∀ x, q x ≤ (d : ℝ) ^ 2 * (2 * ∑ j, ‖b j‖) ^ 2 + (2 * d) ^ 2 * (∑ j, ‖b j‖) ^ 2 := by
    intro x
    have h1 : ‖oscPhysicalStep b x - oscPhysicalStep b (x + h)‖ ≤ 2 * ∑ j, ‖b j‖ :=
      (norm_sub_le _ _).trans (by linarith [hB x, hB (x + h)])
    have h2 : oscStepAmp d x ^ 2 ≤ (2 * d) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_oscStepAmp_le d x) 2
      rwa [sq_abs] at this
    have h3 : ‖oscPhysicalStep b x‖ ^ 2 ≤ (∑ j, ‖b j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
    show (d : ℝ) ^ 2 * ‖oscPhysicalStep b x - oscPhysicalStep b (x + h)‖ ^ 2 +
      oscStepAmp d x ^ 2 * ‖oscPhysicalStep b x‖ ^ 2 ≤ _
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity))
      (mul_le_mul h2 h3 (by positivity) (by positivity))
  have hqint : Integrable ((Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2)).indicator q) volume :=
    (Measure.integrableOn_of_bounded measure_Ico_lt_top.ne hqmeas.aestronglyMeasurable
      (M := (d : ℝ) ^ 2 * (2 * ∑ j, ‖b j‖) ^ 2 + (2 * d) ^ 2 * (∑ j, ‖b j‖) ^ 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hq0 x)]
        exact hqle x)).integrable_indicator measurableSet_Ico
  have hle : -(d : ℝ) / 2 ≤ (d : ℝ) / 2 := by linarith
  have hQeq : ∫ x, (Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2)).indicator q x = oscForm d b := by
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    exact (oscForm_eq_integral hd b).symm
  -- the pointwise bound
  have hPQ : ∀ x, -2 * (A x * φ x).re - ‖φ x‖ ^ 2 +
      2 * (starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re - ‖ψ x‖ ^ 2 ≤
        (Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2)).indicator q x := by
    intro x
    by_cases hx : |x| ≤ M
    · obtain ⟨hx1, hx2⟩ := abs_le.mp hx
      have hxI : x ∈ Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2) := ⟨by linarith, by linarith⟩
      have hxhI : x + h ∈ Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2) := ⟨by linarith, by linarith⟩
      have hCx : oscCenteredStep b x = oscPhysicalStep b x := by
        unfold oscCenteredStep
        exact if_pos hxI
      have hCxh : oscCenteredStep b (x + h) = oscPhysicalStep b (x + h) := by
        unfold oscCenteredStep
        exact if_pos hxhI
      rw [Set.indicator_of_mem hxI]
      have e1 : ‖A x‖ ^ 2 = (d : ℝ) ^ 2 * ‖oscPhysicalStep b x - oscPhysicalStep b (x + h)‖ ^ 2 := by
        simp only [hA, hCx, hCxh]
        rw [← map_sub, norm_mul, Complex.norm_natCast, Complex.norm_conj, mul_pow]
      have e2 : starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x) =
          starRingEnd ℂ ((oscStepAmp d x : ℂ) * oscCenteredStep b x) * ψ x := by
        rw [map_mul, Complex.conj_ofReal]
        ring
      have e3 : ‖(oscStepAmp d x : ℂ) * oscCenteredStep b x‖ ^ 2 =
          oscStepAmp d x ^ 2 * ‖oscPhysicalStep b x‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hCx]
      have k1 := dualForm_neg_re_mul_le (A x) (φ x)
      have k2 := dualForm_re_conj_mul_le ((oscStepAmp d x : ℂ) * oscCenteredStep b x) (ψ x)
      rw [e2]
      show _ ≤ (d : ℝ) ^ 2 * ‖oscPhysicalStep b x - oscPhysicalStep b (x + h)‖ ^ 2 +
        oscStepAmp d x ^ 2 * ‖oscPhysicalStep b x‖ ^ 2
      linarith
    · have hφ0 : φ x = 0 := hφM x (lt_of_not_ge hx)
      have hψ0 : ψ x = 0 := hψM x (lt_of_not_ge hx)
      have hI0 : 0 ≤ (Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2)).indicator q x :=
        Set.indicator_nonneg (fun y _ => hq0 y) x
      rw [hφ0, hψ0]
      simpa using hI0
  rw [htrans, ← hPeq, ← hQeq]
  exact integral_mono i5 hqint hPQ

end BLT

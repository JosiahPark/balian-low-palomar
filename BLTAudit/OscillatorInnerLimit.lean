module

public import BLTAudit.OscillatorL2Convergence

@[expose] public section

/-!
# L4g3a. Inner products of `L²`-convergent families

Proved here, for functions `ℝ → ℂ` and Lebesgue measure:

* `integrable_conj_mul_of_memLp`, `integrable_norm_mul_of_memLp`: for `F, G ∈ L²` the functions
  `conj F · G` and `‖F‖ ‖G‖` are integrable;
* `integral_norm_mul_le_sqrt` (Cauchy–Schwarz): `∫ ‖F‖ ‖G‖ ≤ √(∫ ‖F‖²) √(∫ ‖G‖²)`, from
  Mathlib's Hölder inequality `integral_mul_norm_le_Lp_mul_Lq` with `p = q = 2`;
* `tendsto_integral_conj_mul_of_L2`: if `∫ ‖f_n − u‖² → 0` and `∫ ‖g_n − v‖² → 0`, with
  `f_n, g_n, u, v ∈ L²`, then `∫ conj (f_n) g_n → ∫ conj (u) v`; the error is at most
  `√(∫ ‖f_n − u‖²) √(2 ∫ ‖g_n − v‖² + 2 ∫ ‖v‖²) + √(∫ ‖u‖²) √(∫ ‖g_n − v‖²)`;
* `osc_centered_step_inner_limit`: the same for the centred step functions `oscCenteredStep` of two
  families `b_n`, `c_n` (with grids `d_n`) whose step functions converge in `L²` to `u` and `v`, as
  `osc_centered_step_L2_limit` (L4g2) gives along a subsequence.

What this file does NOT prove: that two families converge along one COMMON subsequence (that is a
hypothesis here; L4g2 gives a subsequence for each family separately, and a common one comes from
applying it to a subsequence of the other), the identity between the integral inner product of the
step functions and the sampled inner product `(1/d) ∑_j conj (b j) c j` (L4g3b), the form liminf
(L4g3c), the lower limits (L4h2); nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

open MeasureTheory Filter Topology

namespace BLT

/-- `conj F · G` is integrable for `F, G ∈ L²`. -/
theorem integrable_conj_mul_of_memLp {F G : ℝ → ℂ} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) : Integrable (fun x => starRingEnd ℂ (F x) * G x) := by
  have hF2 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hG2 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  refine Integrable.mono' (hF2.add hG2)
    ((Complex.continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable).mul
      hG.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  have e : ‖starRingEnd ℂ (F x) * G x‖ = ‖F x‖ * ‖G x‖ := by
    rw [norm_mul, Complex.norm_conj]
  show ‖starRingEnd ℂ (F x) * G x‖ ≤ ‖F x‖ ^ 2 + ‖G x‖ ^ 2
  rw [e]
  nlinarith [sq_nonneg (‖F x‖ - ‖G x‖), norm_nonneg (F x), norm_nonneg (G x)]

/-- `‖F‖ ‖G‖` is integrable for `F, G ∈ L²`. -/
theorem integrable_norm_mul_of_memLp {F G : ℝ → ℂ} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) : Integrable (fun x => ‖F x‖ * ‖G x‖) := by
  have hF2 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hG2 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  refine Integrable.mono' (hF2.add hG2)
    (hF.aestronglyMeasurable.norm.mul hG.aestronglyMeasurable.norm)
    (Filter.Eventually.of_forall fun x => ?_)
  show ‖‖F x‖ * ‖G x‖‖ ≤ ‖F x‖ ^ 2 + ‖G x‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖F x‖ - ‖G x‖), norm_nonneg (F x), norm_nonneg (G x)]

/-- Cauchy–Schwarz for two functions in `L²(ℝ)`. -/
theorem integral_norm_mul_le_sqrt {F G : ℝ → ℂ} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) :
    ∫ x, ‖F x‖ * ‖G x‖ ≤ Real.sqrt (∫ x, ‖F x‖ ^ 2) * Real.sqrt (∫ x, ‖G x‖ ^ 2) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hF' : MemLp F (ENNReal.ofReal 2) volume := by rw [h2]; exact hF
  have hG' : MemLp G (ENNReal.ofReal 2) volume := by rw [h2]; exact hG
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hF' hG'
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

/-- **L4g3a.** Inner products of two `L²`-convergent sequences converge. -/
theorem tendsto_integral_conj_mul_of_L2 {f g : ℕ → ℝ → ℂ} {u v : ℝ → ℂ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hfu : Tendsto (fun n => ∫ x, ‖f n x - u x‖ ^ 2) atTop (𝓝 0))
    (hgv : Tendsto (fun n => ∫ x, ‖g n x - v x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, starRingEnd ℂ (f n x) * g n x) atTop
      (𝓝 (∫ x, starRingEnd ℂ (u x) * v x)) := by
  have hfu' : ∀ n, MemLp (fun x => f n x - u x) 2 volume := fun n => (hf n).sub hu
  have hgv' : ∀ n, MemLp (fun x => g n x - v x) 2 volume := fun n => (hg n).sub hv
  have hbound : ∀ n, ‖(∫ x, starRingEnd ℂ (f n x) * g n x) - ∫ x, starRingEnd ℂ (u x) * v x‖ ≤
      Real.sqrt (∫ x, ‖f n x - u x‖ ^ 2) *
          Real.sqrt (2 * (∫ x, ‖g n x - v x‖ ^ 2) + 2 * ∫ x, ‖v x‖ ^ 2) +
        Real.sqrt (∫ x, ‖u x‖ ^ 2) * Real.sqrt (∫ x, ‖g n x - v x‖ ^ 2) := by
    intro n
    have hI1 := integrable_conj_mul_of_memLp (hf n) (hg n)
    have hI2 := integrable_conj_mul_of_memLp hu hv
    have hN1 := integrable_norm_mul_of_memLp (hfu' n) (hg n)
    have hN2 := integrable_norm_mul_of_memLp hu (hgv' n)
    have hpt : ∀ x, ‖starRingEnd ℂ (f n x) * g n x - starRingEnd ℂ (u x) * v x‖ ≤
        ‖f n x - u x‖ * ‖g n x‖ + ‖u x‖ * ‖g n x - v x‖ := by
      intro x
      have e : starRingEnd ℂ (f n x) * g n x - starRingEnd ℂ (u x) * v x =
          starRingEnd ℂ (f n x - u x) * g n x + starRingEnd ℂ (u x) * (g n x - v x) := by
        rw [map_sub]; ring
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have hg2 := (memLp_two_iff_integrable_sq_norm (hg n).aestronglyMeasurable).mp (hg n)
    have hgv2 := (memLp_two_iff_integrable_sq_norm (hgv' n).aestronglyMeasurable).mp (hgv' n)
    have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    have hG : ∫ x, ‖g n x‖ ^ 2 ≤ 2 * (∫ x, ‖g n x - v x‖ ^ 2) + 2 * ∫ x, ‖v x‖ ^ 2 :=
      integral_le_two_mul_add_two_mul hg2 hgv2 hv2 (Filter.Eventually.of_forall fun x =>
        sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _)
          (by simpa using norm_add_le (g n x - v x) (v x)))
    have hcs1 := integral_norm_mul_le_sqrt (hfu' n) (hg n)
    have hcs2 := integral_norm_mul_le_sqrt hu (hgv' n)
    calc ‖(∫ x, starRingEnd ℂ (f n x) * g n x) - ∫ x, starRingEnd ℂ (u x) * v x‖
        = ‖∫ x, (starRingEnd ℂ (f n x) * g n x - starRingEnd ℂ (u x) * v x)‖ := by
          rw [integral_sub hI1 hI2]
      _ ≤ ∫ x, ‖starRingEnd ℂ (f n x) * g n x - starRingEnd ℂ (u x) * v x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, (‖f n x - u x‖ * ‖g n x‖ + ‖u x‖ * ‖g n x - v x‖) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
            (hN1.add hN2) (Filter.Eventually.of_forall hpt)
      _ = (∫ x, ‖f n x - u x‖ * ‖g n x‖) + ∫ x, ‖u x‖ * ‖g n x - v x‖ := integral_add hN1 hN2
      _ ≤ Real.sqrt (∫ x, ‖f n x - u x‖ ^ 2) * Real.sqrt (∫ x, ‖g n x‖ ^ 2) +
            Real.sqrt (∫ x, ‖u x‖ ^ 2) * Real.sqrt (∫ x, ‖g n x - v x‖ ^ 2) :=
          add_le_add hcs1 hcs2
      _ ≤ _ := by
          first
            | exact add_le_add_right
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _)) _
            | gcongr
  have hlim := ((hfu.sqrt).mul (((hgv.const_mul 2).add_const (2 * ∫ x, ‖v x‖ ^ 2)).sqrt)).add
    ((hgv.sqrt).const_mul (Real.sqrt (∫ x, ‖u x‖ ^ 2)))
  have e0 : Real.sqrt 0 * Real.sqrt (2 * 0 + 2 * ∫ x, ‖v x‖ ^ 2) +
      Real.sqrt (∫ x, ‖u x‖ ^ 2) * Real.sqrt 0 = 0 := by simp
  rw [e0] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hbound hlim)

/-- **L4g3a for the step functions.** If the centred step functions of two families converge in
`L²` to `u` and `v` (as L4g2 gives), their integral inner products converge to `∫ conj (u) v`. -/
theorem osc_centered_step_inner_limit (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (b c : ∀ n, ZMod (d n * d n) → ℂ) {u v : ℝ → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hbu : Tendsto (fun n => ∫ x, ‖oscCenteredStep (b n) x - u x‖ ^ 2) atTop (𝓝 0))
    (hcv : Tendsto (fun n => ∫ x, ‖oscCenteredStep (c n) x - v x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, starRingEnd ℂ (oscCenteredStep (b n) x) * oscCenteredStep (c n) x)
      atTop (𝓝 (∫ x, starRingEnd ℂ (u x) * v x)) :=
  tendsto_integral_conj_mul_of_L2 (fun n => osc_centered_step_memLp (b n))
    (fun n => osc_centered_step_memLp (c n)) hu hv hbu hcv

end BLT

module

public import BLTAudit.OscillatorDualForm
public import BLTAudit.OscillatorL2Convergence

@[expose] public section

/-!
# L4g3c3. The form liminf in dual form

For test functions `φ` (`C¹`, compact support) and `ψ` (continuous, compact support) put
`Λ (u; φ, ψ) = −2 Re ∫ conj (u) φ′ − ∫ ‖φ‖² + 2 Re ∫ conj (u) · 2π x ψ − ∫ ‖ψ‖²` (`oscDualFunctional`).
If `d_n → ∞` and `oscCenteredStep (b_n) → u` in `L² (ℝ)`, then the left side of the dual bound of L4g3c1
(`oscDualApprox`) converges to `Λ (u; φ, ψ)` (L4g3a with L4g3c2, `osc_dualApprox_tendsto`), so
`Λ (u; φ, ψ) − ε ≤ oscForm (d_n) (b_n)` for all large `n` (`osc_dual_liminf`); under a uniform bound
`oscForm (d_n) (b_n) ≤ C`, `Λ (u; φ, ψ) ≤ liminf oscForm (d_n) (b_n) ≤ C` (`osc_dual_le_liminf`,
`osc_dual_le_bound`). For the families of L4g2, along its subsequence: `osc_L2_limit_dual_bound`.

Not proved here: `Λ (u; φ, ψ) ≤ liminf oscForm` with `q₀ (u) = ∫ ‖u′‖² + 4π² x² ‖u‖²` in place of the supremum of
`Λ` over test functions. Identifying that supremum with `q₀ (u)` on the form domain (and `+∞` off it) needs
`H¹ (ℝ)`: weak derivatives and the density of test functions, which this Mathlib does not have.
-/

open MeasureTheory Filter Topology
open scoped Real

namespace BLT

/-- The dual functional
`Λ (u; φ, ψ) = −2 Re ∫ conj (u) φ′ − ∫ ‖φ‖² + 2 Re ∫ conj (u) · 2π x ψ − ∫ ‖ψ‖²`. -/
noncomputable def oscDualFunctional (u φ ψ : ℝ → ℂ) : ℝ :=
  -2 * (∫ x, starRingEnd ℂ (u x) * deriv φ x).re - (∫ x, ‖φ x‖ ^ 2) +
    2 * (∫ x, starRingEnd ℂ (u x) * (((2 * π * x : ℝ) : ℂ) * ψ x)).re - (∫ x, ‖ψ x‖ ^ 2)

/-- The left side of the dual bound of L4g3c1 at fixed `d`. -/
noncomputable def oscDualApprox (d : ℕ) (b : ZMod (d * d) → ℂ) (φ ψ : ℝ → ℂ) : ℝ :=
  -2 * (∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((d : ℂ) * (φ x - φ (x - 1 / d)))).re
    - (∫ x, ‖φ x‖ ^ 2)
    + 2 * (∫ x, starRingEnd ℂ (oscCenteredStep b x) * ((oscStepAmp d x : ℂ) * ψ x)).re
    - (∫ x, ‖ψ x‖ ^ 2)

/-- `s_d ψ ∈ L²` for `ψ ∈ L²`. -/
theorem osc_stepAmp_mul_memLp (d : ℕ) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) :
    MemLp (fun x => (oscStepAmp d x : ℂ) * ψ x) 2 volume := by
  refine (hψ.norm.const_mul (2 * d)).mono'
    ((Complex.measurable_ofReal.comp (measurable_oscStepAmp d)).aestronglyMeasurable.mul
      hψ.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_oscStepAmp_le d x) (norm_nonneg _)

/-- `1 / d ≤ 1` for every natural `d`. -/
theorem lowerSemicont_one_div_le_one (d : ℕ) : 1 / (d : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · simp [h0]
  · exact (div_le_one (by exact_mod_cast h0)).mpr (by exact_mod_cast h0)

/-- The difference quotient `d (φ (x) − φ (x − 1/d))` of a continuous function with compact support is in
`L²`. -/
theorem osc_diffQuot_memLp (d : ℕ) {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    MemLp (fun x => (d : ℂ) * (φ x - φ (x - 1 / (d : ℝ)))) 2 volume := by
  obtain ⟨R, -, hR⟩ := testLim_exists_abs_gt hφs
  have hh0 : 0 ≤ 1 / (d : ℝ) := by positivity
  have hh1 := lowerSemicont_one_div_le_one d
  have hc : Continuous (fun x => (d : ℂ) * (φ x - φ (x - 1 / (d : ℝ)))) := by fun_prop
  refine hc.memLp_of_hasCompactSupport (dualForm_hasCompactSupport (M := R + 1) (fun x hx => ?_))
  have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport (hR x (by linarith))
  have h2 : φ (x - 1 / (d : ℝ)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport (hR _ ?_)
    have : |x| ≤ |x - 1 / (d : ℝ)| + |1 / (d : ℝ)| := by
      calc |x| = |(x - 1 / (d : ℝ)) + 1 / (d : ℝ)| := by congr 1; ring
        _ ≤ |x - 1 / (d : ℝ)| + |1 / (d : ℝ)| := abs_add_le _ _
    rw [abs_of_nonneg hh0] at this
    linarith
  rw [h1, h2]
  simp

/-- `x ↦ 2π x ψ (x)` is in `L²` for continuous `ψ` with compact support. -/
theorem osc_xmul_memLp {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    MemLp (fun x => ((2 * π * x : ℝ) : ℂ) * ψ x) 2 volume := by
  obtain ⟨R, -, hR⟩ := testLim_exists_abs_gt hψs
  have hc : Continuous (fun x => ((2 * π * x : ℝ) : ℂ) * ψ x) := by fun_prop
  refine hc.memLp_of_hasCompactSupport (dualForm_hasCompactSupport (M := R) (fun x hx => ?_))
  rw [image_eq_zero_of_notMem_tsupport (hR x hx), mul_zero]

/-- **The approximants converge.** If `d_n → ∞` and `oscCenteredStep (b_n) → u` in `L²`, the left side of
the dual bound of L4g3c1 converges to `Λ (u; φ, ψ)`. -/
theorem osc_dualApprox_tendsto (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)] (hg : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hbu : Tendsto (fun n => ∫ x, ‖oscCenteredStep (b n) x - u x‖ ^ 2) atTop (𝓝 0))
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) :
    Tendsto (fun n => oscDualApprox (d n) (b n) φ ψ) atTop (𝓝 (oscDualFunctional u φ ψ)) := by
  have hφc : Continuous φ := hφ.continuous
  have hdφL2 : MemLp (deriv φ) 2 volume :=
    (hφ.continuous_deriv le_rfl).memLp_of_hasCompactSupport hφs.deriv
  have hψL2 : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hψs
  have h1 := tendsto_integral_conj_mul_of_L2 (f := fun n => oscCenteredStep (b n))
    (g := fun n x => (d n : ℂ) * (φ x - φ (x - 1 / (d n : ℝ))))
    (fun n => osc_centered_step_memLp (b n)) (fun n => osc_diffQuot_memLp (d n) hφc hφs) hu hdφL2
    hbu (osc_diffQuot_L2_limit hφ hφs d hg)
  have h2 := tendsto_integral_conj_mul_of_L2 (f := fun n => oscCenteredStep (b n))
    (g := fun n x => (oscStepAmp (d n) x : ℂ) * ψ x)
    (fun n => osc_centered_step_memLp (b n)) (fun n => osc_stepAmp_mul_memLp (d n) hψL2) hu
    (osc_xmul_memLp hψ hψs) hbu (osc_stepAmp_L2_limit hψ hψs d hg)
  have hre1 := (Complex.continuous_re.tendsto _).comp h1
  have hre2 := (Complex.continuous_re.tendsto _).comp h2
  exact (((hre1.const_mul (-2)).sub_const _).add (hre2.const_mul 2)).sub_const _

/-- **L4g3c3, the form liminf in dual form.** For `d_n → ∞` and `oscCenteredStep (b_n) → u` in `L² (ℝ)`, and
test functions `φ` (`C¹`, compact support) and `ψ` (continuous, compact support): for every `ε > 0`,
`Λ (u; φ, ψ) − ε ≤ oscForm (d_n) (b_n)` for all large `n`. -/
theorem osc_dual_liminf (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)] (hg : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hbu : Tendsto (fun n => ∫ x, ‖oscCenteredStep (b n) x - u x‖ ^ 2) atTop (𝓝 0))
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, oscDualFunctional u φ ψ - ε ≤ oscForm (d n) (b n) := by
  have hT := osc_dualApprox_tendsto d hg b hu hbu hφ hφs hψ hψs
  obtain ⟨Rφ, hRφ0, hRφ⟩ := testLim_exists_abs_gt hφs
  obtain ⟨Rψ, hRψ0, hRψ⟩ := testLim_exists_abs_gt hψs
  have hev1 : ∀ᶠ n in atTop, oscDualFunctional u φ ψ - ε < oscDualApprox (d n) (b n) φ ψ :=
    hT.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n in atTop, 2 * (max Rφ Rψ + 1) + 1 ≤ (d n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hg).eventually (eventually_ge_atTop _)
  filter_upwards [hev1, hev2] with n h1 h2
  have hM0 : 0 ≤ max Rφ Rψ := le_trans hRφ0 (le_max_left _ _)
  have hdR : (0 : ℝ) < d n := by linarith
  have hdpos : 0 < d n := by exact_mod_cast hdR
  have hb := osc_dual_bound hdpos (b n) hφ.continuous hψ (M := max Rφ Rψ)
    (fun x hx => image_eq_zero_of_notMem_tsupport
      (hRφ x (lt_of_le_of_lt (le_max_left _ _) hx)))
    (fun x hx => image_eq_zero_of_notMem_tsupport
      (hRψ x (lt_of_le_of_lt (le_max_right _ _) hx)))
    (by linarith)
  exact h1.le.trans hb

/-- **L4g3c3 under a uniform bound.** If moreover `oscForm (d_n) (b_n) ≤ C` for all `n`, then
`Λ (u; φ, ψ) ≤ liminf oscForm (d_n) (b_n)`. -/
theorem osc_dual_le_liminf (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)] (hg : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hbu : Tendsto (fun n => ∫ x, ‖oscCenteredStep (b n) x - u x‖ ^ 2) atTop (𝓝 0))
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) {C : ℝ} (hC : ∀ n, oscForm (d n) (b n) ≤ C) :
    oscDualFunctional u φ ψ ≤ liminf (fun n => oscForm (d n) (b n)) atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hC)
    (osc_dual_liminf d hg b hu hbu hφ hφs hψ hψs hε)
  linarith

/-- **L4g3c3 under a uniform bound.** If `oscForm (d_n) (b_n) ≤ C` for all `n`, then `Λ (u; φ, ψ) ≤ C`. -/
theorem osc_dual_le_bound (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)] (hg : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hbu : Tendsto (fun n => ∫ x, ‖oscCenteredStep (b n) x - u x‖ ^ 2) atTop (𝓝 0))
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) {C : ℝ} (hC : ∀ n, oscForm (d n) (b n) ≤ C) :
    oscDualFunctional u φ ψ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := (osc_dual_liminf d hg b hu hbu hφ hφs hψ hψs hε).exists
  linarith [hC n]

/-- **L4g3c3 for the families of L4g2.** Along the subsequence of `osc_centered_step_L2_limit`, the
`L²` limit `u` satisfies `Λ (u; φ, ψ) ≤ C` for all test functions `φ` (`C¹`, compact support) and `ψ`
(continuous, compact support), where `C` bounds the forms. -/
theorem osc_L2_limit_dual_bound (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (hg : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C)
    (hm : ∀ n, (1 / (d n : ℝ)) * ∑ j, ‖b n j‖ ^ 2 ≤ 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : ℝ → ℂ, MemLp u 2 volume ∧
      Tendsto (fun n => ∫ x, ‖oscCenteredStep (b (σ n)) x - u x‖ ^ 2) atTop (𝓝 0) ∧
      ∀ φ ψ : ℝ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → Continuous ψ → HasCompactSupport ψ →
        oscDualFunctional u φ ψ ≤ C := by
  obtain ⟨σ, hσ, u, -, hu, hlim⟩ := osc_centered_step_L2_limit d hd hg b hC hm
  refine ⟨σ, hσ, u, hu, hlim, fun φ ψ hφ hφs hψ hψs => ?_⟩
  haveI : ∀ n, NeZero ((fun n => d (σ n)) n * (fun n => d (σ n)) n) := fun n =>
    inferInstanceAs (NeZero (d (σ n) * d (σ n)))
  exact osc_dual_le_bound (fun n => d (σ n)) (hg.comp hσ.tendsto_atTop) (fun n => b (σ n)) hu hlim
    hφ hφs hψ hψs (fun n => hC (σ n))

end BLT

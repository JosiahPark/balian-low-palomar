module

public import BLTAudit.OscillatorInnerLimit

@[expose] public section

/-!
# L4g3c2. The limits on the test side

For `d_n → ∞`:
- `∫ ‖d_n (φ (x) − φ (x − 1/d_n)) − φ′ (x)‖² → 0` for `φ` of class `C¹` with compact support
  (`osc_diffQuot_L2_limit`): by the mean value inequality and the uniform continuity of `φ′`, the difference
  quotients converge to `φ′` uniformly, on a common bounded support;
- `∫ ‖s_{d_n} (x) ψ (x) − 2π x ψ (x)‖² → 0` for continuous `ψ` with compact support
  (`osc_stepAmp_L2_limit`), where `s_d (x) = 2 d sin (π ⌊x d⌋ / d²)` is the step amplitude
  (`oscStepAmp`): on `|x| ≤ R`, `|s_d (x) − 2π x| ≤ (2π + 2π³ (R + 1)³) / d` (`abs_oscStepAmp_sub_le`).
-/

open MeasureTheory Filter Topology
open scoped Real

namespace BLT

/-- The step amplitude `s_d (x) = 2 d sin (π ⌊x d⌋ / d²)`; `s_d (x)²` is the potential `V_d` of the cell of
`x` (`oscForm`). -/
noncomputable def oscStepAmp (d : ℕ) (x : ℝ) : ℝ :=
  2 * (d : ℝ) * Real.sin (π * ((⌊x * (d : ℝ)⌋ : ℤ) : ℝ) / (d : ℝ) ^ 2)

theorem measurable_oscStepAmp (d : ℕ) : Measurable (oscStepAmp d) := by
  show Measurable (fun x : ℝ => 2 * (d : ℝ) * Real.sin (π * ((⌊x * (d : ℝ)⌋ : ℤ) : ℝ) / (d : ℝ) ^ 2))
  have hfl : Measurable (fun x : ℝ => ((⌊x * (d : ℝ)⌋ : ℤ) : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact measurable_const.mul (Real.measurable_sin.comp ((measurable_const.mul hfl).div_const _))

theorem abs_oscStepAmp_le (d : ℕ) (x : ℝ) : |oscStepAmp d x| ≤ 2 * d := by
  unfold oscStepAmp
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * d)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- `|sin θ − θ| ≤ |θ|³` for `|θ| ≤ 1`. -/
theorem testLim_abs_sin_sub_self_le {θ : ℝ} (h : |θ| ≤ 1) : |Real.sin θ - θ| ≤ |θ| ^ 3 := by
  have hb := Real.sin_bound h
  have h3 : |θ ^ 3 / 6| = |θ| ^ 3 / 6 := by
    rw [abs_div, abs_pow]
    norm_num
  have h5 : |θ| ^ 5 ≤ |θ| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) h (by norm_num)
  have h0 : 0 ≤ |θ| ^ 3 := pow_nonneg (abs_nonneg _) 3
  calc |Real.sin θ - θ| = |(Real.sin θ - (θ - θ ^ 3 / 6)) + -(θ ^ 3 / 6)| := by
        congr 1
        ring
    _ ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + |-(θ ^ 3 / 6)| := abs_add_le _ _
    _ = |Real.sin θ - (θ - θ ^ 3 / 6)| + |θ| ^ 3 / 6 := by rw [abs_neg, h3]
    _ ≤ |θ| ^ 5 / 100 + |θ| ^ 3 / 6 := by linarith
    _ ≤ |θ| ^ 3 := by linarith

/-- On `|x| ≤ R`, for `d ≥ 1` and `π (R + 1) ≤ d`: `|s_d (x) − 2π x| ≤ (2π + 2π³ (R + 1)³) / d`. -/
theorem abs_oscStepAmp_sub_le {d : ℕ} {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) (hd1 : 1 ≤ (d : ℝ))
    (hdR : π * (R + 1) ≤ d) :
    |oscStepAmp d x - 2 * π * x| ≤ (2 * π + 2 * π ^ 3 * (R + 1) ^ 3) / d := by
  have hp : (0 : ℝ) < d := by linarith
  have hk1 : ((⌊x * (d : ℝ)⌋ : ℤ) : ℝ) ≤ x * d := Int.floor_le _
  have hk2 : x * d < ((⌊x * (d : ℝ)⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  set k : ℝ := ((⌊x * (d : ℝ)⌋ : ℤ) : ℝ) with hk
  have hkx : |k - x * d| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hxd : |x * d| ≤ R * d := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hx hp.le
  have hkabs : |k| ≤ (R + 1) * d := by
    calc |k| = |(k - x * d) + x * d| := by congr 1; ring
      _ ≤ |k - x * d| + |x * d| := abs_add_le _ _
      _ ≤ 1 + R * d := by linarith
      _ ≤ (R + 1) * d := by nlinarith
  set θ : ℝ := π * k / (d : ℝ) ^ 2 with hθ
  have hθabs : |θ| ≤ π * (R + 1) / d := by
    rw [hθ, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2), div_le_div_iff₀ (by positivity) hp]
    calc π * |k| * d ≤ π * ((R + 1) * d) * d := by gcongr
      _ = π * (R + 1) * d ^ 2 := by ring
  have hθ1 : |θ| ≤ 1 := hθabs.trans ((div_le_one hp).mpr hdR)
  have hsin := testLim_abs_sin_sub_self_le hθ1
  have hamp : oscStepAmp d x = 2 * d * Real.sin θ := rfl
  have hsplit : oscStepAmp d x - 2 * π * x =
      2 * d * (Real.sin θ - θ) + 2 * π * (k - x * d) / d := by
    rw [hamp, hθ]
    first
      | (field_simp; ring)
      | field_simp
  rw [hsplit]
  have h1 : |2 * d * (Real.sin θ - θ)| ≤ 2 * π ^ 3 * (R + 1) ^ 3 / d := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
    have hθ3 : |θ| ^ 3 ≤ (π * (R + 1) / d) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθabs 3
    calc 2 * d * |Real.sin θ - θ| ≤ 2 * d * (π * (R + 1) / d) ^ 3 := by
          gcongr
          exact hsin.trans hθ3
      _ = 2 * π ^ 3 * (R + 1) ^ 3 / d ^ 2 := by
          first
            | (field_simp; ring)
            | field_simp
      _ ≤ 2 * π ^ 3 * (R + 1) ^ 3 / d := by
          apply div_le_div_of_nonneg_left (by positivity) hp
          nlinarith
  have h2 : |2 * π * (k - x * d) / d| ≤ 2 * π / d := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hp]
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith [Real.pi_pos, hkx, abs_nonneg (k - x * d)]
  calc _ ≤ |2 * d * (Real.sin θ - θ)| + |2 * π * (k - x * d) / d| := abs_add_le _ _
    _ ≤ 2 * π ^ 3 * (R + 1) ^ 3 / d + 2 * π / d := add_le_add h1 h2
    _ = _ := by ring

/-- A function with compact support vanishes off some `[−R, R]` with `R ≥ 0`, together with its
topological support. -/
theorem testLim_exists_abs_gt {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    ∃ R, 0 ≤ R ∧ ∀ x, R < |x| → x ∉ tsupport f := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx hmem => ?_⟩
  have h := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  have := le_max_left R 0
  linarith

/-- **L4g3c2, potential side.** `∫ ‖s_{d_n} ψ − 2π x ψ‖² → 0` for continuous `ψ` with compact support. -/
theorem osc_stepAmp_L2_limit {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => ∫ x, ‖(oscStepAmp (d n) x : ℂ) * ψ x - ((2 * π * x : ℝ) : ℂ) * ψ x‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨R, hR0, hRs⟩ := testLim_exists_abs_gt hψs
  have hI : Integrable (fun x => ‖ψ x‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport (f := fun x => ‖ψ x‖ ^ 2) (by fun_prop)
      (hψs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hev : ∀ᶠ n in atTop, max 1 (π * (R + 1)) ≤ (d n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hd).eventually (eventually_ge_atTop _)
  have hbound : ∀ᶠ n in atTop,
      ∫ x, ‖(oscStepAmp (d n) x : ℂ) * ψ x - ((2 * π * x : ℝ) : ℂ) * ψ x‖ ^ 2 ≤
        ((2 * π + 2 * π ^ 3 * (R + 1) ^ 3) / d n) ^ 2 * ∫ x, ‖ψ x‖ ^ 2 := by
    filter_upwards [hev] with n hn
    have hd1 : 1 ≤ (d n : ℝ) := le_trans (le_max_left _ _) hn
    have hdR : π * (R + 1) ≤ d n := le_trans (le_max_right _ _) hn
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (hI.const_mul _) (Eventually.of_forall fun x => ?_)
    have e : (oscStepAmp (d n) x : ℂ) * ψ x - ((2 * π * x : ℝ) : ℂ) * ψ x =
        ((oscStepAmp (d n) x - 2 * π * x : ℝ) : ℂ) * ψ x := by
      push_cast
      ring
    show ‖(oscStepAmp (d n) x : ℂ) * ψ x - ((2 * π * x : ℝ) : ℂ) * ψ x‖ ^ 2 ≤
      ((2 * π + 2 * π ^ 3 * (R + 1) ^ 3) / d n) ^ 2 * ‖ψ x‖ ^ 2
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hx : |x| ≤ R
    · have hab := abs_oscStepAmp_sub_le hR0 hx hd1 hdR
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab 2) (by positivity)
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (hRs x (lt_of_not_ge hx))
      simp [h0]
  have hlim : Tendsto (fun n => ((2 * π + 2 * π ^ 3 * (R + 1) ^ 3) / (d n : ℝ)) ^ 2 *
      ∫ x, ‖ψ x‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (2 * π + 2 * π ^ 3 * (R + 1) ^ 3) / (d n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
    simpa using (h1.pow 2).mul_const (∫ x, ‖ψ x‖ ^ 2)
  exact squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => by positivity)
    hbound hlim

/-- The difference quotient of a `C¹` function converges to its derivative uniformly: for every
`ε > 0` there is `δ > 0` with `‖(1/h) (φ (x) − φ (x − h)) − φ′ (x)‖ ≤ ε` for `0 < h < δ` and all `x`. -/
theorem testLim_diffQuot_uniform {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ x : ℝ,
      ‖φ x - φ (x - h) - (h : ℂ) * deriv φ x‖ ≤ ε * h := by
  have hderiv : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable one_ne_zero) x).hasDerivAt
  have hcont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have huc : UniformContinuous (deriv φ) := hφs.deriv.uniformContinuous_of_continuous hcont
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine ⟨δ, hδ, fun h hh hhδ x => ?_⟩
  set c := deriv φ x
  -- `g t = φ t − t c` has derivative `φ′ t − c`, of norm `< ε` on `[x − h, x]`
  have hg : ∀ t ∈ Set.Icc (x - h) x,
      HasDerivWithinAt (fun t : ℝ => φ t - (t : ℂ) * c) (deriv φ t - c) (Set.Icc (x - h) x) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c t := by
      first
        | simpa using ((hasDerivAt_id t).ofReal_comp).mul_const c
        | simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
    exact ((hderiv t).sub h1).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico (x - h) x, ‖deriv φ t - c‖ ≤ ε := by
    intro t ht
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [ht.2])]
      linarith [ht.1]
    rw [← dist_eq_norm]
    exact (hδε hdist).le
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hg hb x ⟨by linarith, le_rfl⟩
  have e : φ x - (x : ℂ) * c - (φ (x - h) - ((x - h : ℝ) : ℂ) * c) = φ x - φ (x - h) - (h : ℂ) * c := by
    push_cast
    ring
  beta_reduce at hmvt
  rw [e] at hmvt
  calc ‖φ x - φ (x - h) - (h : ℂ) * c‖ ≤ ε * (x - (x - h)) := hmvt
    _ = ε * h := by ring

/-- **L4g3c2, kinetic side.** `∫ ‖d_n (φ (x) − φ (x − 1/d_n)) − φ′ (x)‖² → 0` for `φ` of class `C¹` with
compact support. -/
theorem osc_diffQuot_L2_limit {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => ∫ x, ‖(d n : ℂ) * (φ x - φ (x - 1 / (d n : ℝ))) - deriv φ x‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨R, hR0, hRs⟩ := testLim_exists_abs_gt hφs
  have hdn : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  set L : ℝ := 2 * (R + 1) + 2 with hL
  have hLpos : 0 < L := by rw [hL]; linarith
  -- the eventual bound `∫ ≤ ε L` for `0 < ε ≤ 1`
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ n in atTop,
      ∫ x, ‖(d n : ℂ) * (φ x - φ (x - 1 / (d n : ℝ))) - deriv φ x‖ ^ 2 ≤ ε * L := by
    intro ε hε hε1
    obtain ⟨δ, hδ, hδε⟩ := testLim_diffQuot_uniform hφ hφs hε
    have hev : ∀ᶠ n in atTop, max 1 (2 / δ) ≤ (d n : ℝ) := hdn.eventually (eventually_ge_atTop _)
    filter_upwards [hev] with n hn
    have hd1 : 1 ≤ (d n : ℝ) := le_trans (le_max_left _ _) hn
    have hp : (0 : ℝ) < d n := by linarith
    set h : ℝ := 1 / (d n : ℝ) with hh
    have hh0 : 0 < h := by positivity
    have hh1 : h ≤ 1 := by rw [hh, div_le_one hp]; exact hd1
    have hhδ : h < δ := by
      have h2 : 2 / δ ≤ (d n : ℝ) := le_trans (le_max_right _ _) hn
      rw [hh, div_lt_iff₀ hp]
      have := (div_le_iff₀ hδ).mp h2
      linarith
    -- pointwise: `‖·‖ ≤ ε`, and `= 0` off `[−(R + 1), R + 1]`
    have hpt : ∀ x, ‖(d n : ℂ) * (φ x - φ (x - h)) - deriv φ x‖ ≤ ε := by
      intro x
      have hx := hδε h hh0 hhδ x
      have hdC : (d n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      have e : (d n : ℂ) * (φ x - φ (x - h)) - deriv φ x =
          (d n : ℂ) * (φ x - φ (x - h) - (h : ℂ) * deriv φ x) := by
        have e1 : (d n : ℂ) * (h : ℂ) = 1 := by
          rw [hh]
          push_cast
          field_simp
        linear_combination (deriv φ x) * e1
      rw [e, norm_mul, Complex.norm_natCast]
      calc (d n : ℝ) * ‖φ x - φ (x - h) - (h : ℂ) * deriv φ x‖ ≤ (d n : ℝ) * (ε * h) :=
            mul_le_mul_of_nonneg_left hx hp.le
        _ = ε := by rw [hh]; field_simp [hp.ne']
    have hzero : ∀ x, R + 1 < |x| → (d n : ℂ) * (φ x - φ (x - h)) - deriv φ x = 0 := by
      intro x hx
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport (hRs x (by linarith))
      have h2 : φ (x - h) = 0 := by
        refine image_eq_zero_of_notMem_tsupport (hRs _ ?_)
        have : |x| ≤ |x - h| + |h| := by
          calc |x| = |(x - h) + h| := by congr 1; ring
            _ ≤ |x - h| + |h| := abs_add_le _ _
        rw [abs_of_pos hh0] at this
        linarith
      have h3 : deriv φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hRs x (by linarith) (tsupport_deriv_subset hm))
      rw [h1, h2, h3]
      simp
    have hg : Integrable ((Set.Icc (-(R + 1)) (R + 1)).indicator (fun _ => ε)) volume :=
      (show IntegrableOn (fun _ : ℝ => ε) (Set.Icc (-(R + 1)) (R + 1)) volume from
        integrable_const ε).integrable_indicator measurableSet_Icc
    calc ∫ x, ‖(d n : ℂ) * (φ x - φ (x - h)) - deriv φ x‖ ^ 2
        ≤ ∫ x, (Set.Icc (-(R + 1)) (R + 1)).indicator (fun _ => ε) x := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hg
            (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Set.Icc (-(R + 1)) (R + 1)
          · rw [Set.indicator_of_mem hx]
            have h1 := hpt x
            have h2 : ‖(d n : ℂ) * (φ x - φ (x - h)) - deriv φ x‖ ^ 2 ≤ ε ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            show ‖(d n : ℂ) * (φ x - φ (x - h)) - deriv φ x‖ ^ 2 ≤ ε
            nlinarith [mul_le_mul_of_nonneg_left hε1 hε.le]
          · rw [Set.indicator_of_notMem hx]
            have hx' : R + 1 < |x| := by
              by_contra hc
              exact hx (abs_le.mp (not_lt.mp hc))
            show ‖(d n : ℂ) * (φ x - φ (x - h)) - deriv φ x‖ ^ 2 ≤ 0
            rw [hzero x hx', norm_zero]
            norm_num
      _ = ε * (2 * (R + 1)) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
      _ ≤ ε * L := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          rw [hL]
          linarith
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (integral_nonneg fun x => by positivity), fun a ha => ?_⟩
  set ε := min 1 (a / (2 * L)) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεa : ε * L < a := by
    have : ε ≤ a / (2 * L) := min_le_right _ _
    calc ε * L ≤ a / (2 * L) * L := mul_le_mul_of_nonneg_right this hLpos.le
      _ = a / 2 := by field_simp
      _ < a := by linarith
  filter_upwards [hbound ε hε hε1] with n hn
  exact lt_of_le_of_lt hn hεa

end BLT

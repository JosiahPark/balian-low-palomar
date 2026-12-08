module

public import BLTAudit.OscillatorCompactnessL2

@[expose] public section

/-!
# Convergence in L²(ℝ) of the centered oscillator step functions (L4g2)

Under the hypotheses of L4g1 (grid sizes tending to infinity, a common
oscillator form bound and sampled mass at most one), the limit `u` of the
subsequence of `osc_centered_step_local_limit` is in L²(ℝ), and the centered
step functions converge to it in L²(ℝ): the integral of
`‖oscCenteredStep (b (φ n)) x - u x‖²` over the line tends to zero
(`osc_centered_step_L2_limit`).

The argument is the abstract `l2_limit_of_local_uniform_of_tight`: locally
uniform convergence, a common pointwise bound and uniformly small tails make
the sequence Cauchy in L², and the exhausting intervals `(-i, i]` carry the
estimates over to the limit. The tails are those of
`osc_centered_physical_tail_le`.

Not proved here: the form liminf `q₀ (u) ≤ liminf oscForm` and the convergence
of sampled inner products (L4g3), and nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1. Convergence is stated for the Bochner integral of
the squared distance, together with `MemLp u 2`; nothing is stated about
`eLpNorm` or the space `Lp`.
-/

open MeasureTheory Filter Topology
namespace BLT

/-- A nonnegative real below `p + q` has square at most `2p² + 2q²`. -/
theorem sq_le_two_mul_sq_add_two_mul_sq {x p q : ℝ} (hx : 0 ≤ x) (h : x ≤ p + q) :
    x^2 ≤ 2 * p^2 + 2 * q^2 := by
  have h2 : x^2 ≤ (p + q)^2 := pow_le_pow_left₀ hx h 2
  nlinarith [sq_nonneg (p - q)]

/-- Squared distance of two points measured from a common third point. -/
theorem norm_sub_sq_le_two_mul (a b c : ℂ) :
    ‖a - b‖^2 ≤ 2 * ‖a - c‖^2 + 2 * ‖b - c‖^2 := by
  refine sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) ?_
  have h := norm_sub_le (a - c) (b - c)
  rwa [sub_sub_sub_cancel_right] at h

/-- Squared triangle inequality through an intermediate point. -/
theorem norm_sub_sq_le_through (a b c : ℂ) :
    ‖a - c‖^2 ≤ 2 * ‖a - b‖^2 + 2 * ‖b - c‖^2 := by
  refine sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) ?_
  have h := norm_add_le (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

/-- Monotonicity and linearity of the integral in one step. -/
theorem integral_le_two_mul_add_two_mul {μ : Measure ℝ} {g a c : ℝ → ℝ}
    (hg : Integrable g μ) (ha : Integrable a μ) (hc : Integrable c μ)
    (h : ∀ᵐ x ∂μ, g x ≤ 2 * a x + 2 * c x) :
    (∫ x, g x ∂μ) ≤ 2 * (∫ x, a x ∂μ) + 2 * ∫ x, c x ∂μ := by
  have ha2 : Integrable (fun x => 2 * a x) μ := ha.const_mul 2
  have hc2 : Integrable (fun x => 2 * c x) μ := hc.const_mul 2
  calc
    (∫ x, g x ∂μ) ≤ ∫ x, (2 * a x + 2 * c x) ∂μ :=
      integral_mono_ae hg (ha2.add hc2) h
    _ = (∫ x, 2 * a x ∂μ) + ∫ x, 2 * c x ∂μ := integral_add ha2 hc2
    _ = 2 * (∫ x, a x ∂μ) + 2 * ∫ x, c x ∂μ := by
      rw [integral_const_mul, integral_const_mul]

/-- A nonnegative integrable function is at most its tail plus its integral
over the middle interval. -/
theorem integral_le_tail_add_middle {g : ℝ → ℝ} (hg : Integrable g volume)
    (h0 : ∀ x, 0 ≤ g x) (m : ℕ) :
    (∫ x, g x) ≤ (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, g x) +
      ∫ x in Set.Ioc (-(m:ℝ)) (m:ℝ), g x := by
  have hT : MeasurableSet {x : ℝ | (m:ℝ) ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hsub : {x : ℝ | (m:ℝ) ≤ |x|}ᶜ ⊆ Set.Ioc (-(m:ℝ)) (m:ℝ) := by
    intro x hx
    have h : ¬ ((m:ℝ) ≤ |x|) := hx
    have h' : |x| < (m:ℝ) := not_le.mp h
    exact ⟨(abs_lt.mp h').1, (abs_lt.mp h').2.le⟩
  have hmid : (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}ᶜ, g x) ≤
      ∫ x in Set.Ioc (-(m:ℝ)) (m:ℝ), g x :=
    setIntegral_mono_set hg.integrableOn (Filter.Eventually.of_forall h0)
      (Filter.EventuallySubset.of_subset hsub)
  have hsplit : (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, g x) +
      (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}ᶜ, g x) = ∫ x, g x :=
    integral_add_compl hT hg
  linarith

/-- The intervals `(-i, i]` exhaust the line. -/
theorem aecover_Ioc_neg_nat :
    AECover (volume : Measure ℝ) atTop (fun i : ℕ => Set.Ioc (-(i:ℝ)) (i:ℝ)) := by
  have hb : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun i : ℕ => -(i:ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hb
  exact aecover_Ioc ha hb

/-- The integral of a constant over `(-i, i]`. -/
theorem setIntegral_Ioc_neg_nat_const (i : ℕ) (c : ℝ) :
    (∫ _ in Set.Ioc (-(i:ℝ)) (i:ℝ), c) = c * (2 * (i:ℝ)) := by
  have hi : -(i:ℝ) ≤ (i:ℝ) := neg_le_self (Nat.cast_nonneg i)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hi, smul_eq_mul]
  ring

/-- A function bounded by `c` on `(-i, i]` has integral at most `c · 2i` there. -/
theorem setIntegral_Ioc_neg_nat_le {g : ℝ → ℝ} {c : ℝ} (i : ℕ)
    (hg : IntegrableOn g (Set.Ioc (-(i:ℝ)) (i:ℝ)) volume)
    (h : ∀ x ∈ Set.Ioc (-(i:ℝ)) (i:ℝ), g x ≤ c) :
    (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), g x) ≤ c * (2 * (i:ℝ)) := by
  have hc : IntegrableOn (fun _ : ℝ => c) (Set.Ioc (-(i:ℝ)) (i:ℝ)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  calc
    (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), g x) ≤ ∫ _ in Set.Ioc (-(i:ℝ)) (i:ℝ), c :=
      setIntegral_mono_on hg hc measurableSet_Ioc h
    _ = c * (2 * (i:ℝ)) := setIntegral_Ioc_neg_nat_const i c

/-- Locally uniform convergence, a common pointwise bound and uniformly small
tails give a square-integrable limit and convergence of the integrated squared
distance. -/
theorem l2_limit_of_local_uniform_of_tight {f : ℕ → ℝ → ℂ} {u : ℝ → ℂ} {M : ℝ}
    (hloc : ∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-(m:ℝ)) (m:ℝ),
      dist (f n x) (u x) < ε)
    (hmem : ∀ n, MemLp (f n) 2 volume)
    (hsup : ∀ n x, ‖f n x‖^2 ≤ M)
    (htight : ∀ ε > (0:ℝ), ∃ m : ℕ, ∀ n,
      (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, ‖f n x‖^2) ≤ ε) :
    MemLp u 2 volume ∧ Tendsto (fun n => ∫ x, ‖f n x - u x‖^2) atTop (𝓝 0) := by
  -- the squared form of the local convergence, on the intervals `(-m, m]`
  have hloc2 : ∀ m : ℕ, ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ x ∈ Set.Ioc (-(m:ℝ)) (m:ℝ), ‖f n x - u x‖^2 ≤ η := by
    intro m η hη
    filter_upwards [hloc m (Real.sqrt η) (Real.sqrt_pos.mpr hη)] with n hn
    intro x hx
    have h := hn x (Set.Ioc_subset_Icc_self hx)
    rw [dist_eq_norm] at h
    calc
      ‖f n x - u x‖^2 ≤ (Real.sqrt η)^2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
      _ = η := Real.sq_sqrt hη.le
  -- the limit is a pointwise limit, hence measurable
  have hpt : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)) := by
    intro x
    obtain ⟨m, hm⟩ := exists_nat_ge |x|
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hloc m ε hε] with n hn
    exact hn x ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hmeas : AEStronglyMeasurable u volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hmem n).aestronglyMeasurable)
      (Filter.Eventually.of_forall hpt)
  have hfint : ∀ n, Integrable (fun x => ‖f n x‖^2) volume := fun n =>
    (hmem n).integrable_norm_pow (p := 2) (by decide)
  have hcov := aecover_Ioc_neg_nat
  -- a bound for the mass of every term
  obtain ⟨m₁, hm₁⟩ := htight 1 one_pos
  have hmass : ∀ n, (∫ x, ‖f n x‖^2) ≤ 1 + M * (2 * (m₁:ℝ)) := by
    intro n
    have h1 : (∫ x, ‖f n x‖^2) ≤ (∫ x in {x : ℝ | (m₁:ℝ) ≤ |x|}, ‖f n x‖^2) +
        ∫ x in Set.Ioc (-(m₁:ℝ)) (m₁:ℝ), ‖f n x‖^2 :=
      integral_le_tail_add_middle (hfint n) (fun x => sq_nonneg _) m₁
    have h2 : (∫ x in Set.Ioc (-(m₁:ℝ)) (m₁:ℝ), ‖f n x‖^2) ≤ M * (2 * (m₁:ℝ)) :=
      setIntegral_Ioc_neg_nat_le m₁ (hfint n).integrableOn fun x _ => hsup n x
    linarith [hm₁ n]
  -- the limit is square integrable
  have huint : Integrable (fun x => ‖u x‖^2) volume := by
    have key : ∀ i : ℕ,
        IntegrableOn (fun x => ‖u x‖^2) (Set.Ioc (-(i:ℝ)) (i:ℝ)) volume ∧
        (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖u x‖^2) ≤ 2 * (1 + M * (2 * (m₁:ℝ))) + 1 := by
      intro i
      have hS : (0:ℝ) < (i:ℝ) + 1 := by positivity
      have hη : (0:ℝ) < 1/4/((i:ℝ) + 1) := by positivity
      obtain ⟨k, hk⟩ := (hloc2 i _ hη).exists
      have hdom : ∀ x ∈ Set.Ioc (-(i:ℝ)) (i:ℝ),
          ‖u x‖^2 ≤ 2 * ‖f k x‖^2 + 2 * (1/4/((i:ℝ) + 1)) := by
        intro x hx
        have h1 : ‖u x‖ ≤ ‖f k x‖ + ‖f k x - u x‖ := by
          have h := norm_sub_le (f k x) (f k x - u x)
          rwa [sub_sub_cancel] at h
        have h2 := sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg (u x)) h1
        linarith [hk x hx]
      have hui : IntegrableOn (fun x => ‖u x‖^2) (Set.Ioc (-(i:ℝ)) (i:ℝ)) volume := by
        refine Measure.integrableOn_of_bounded (M := 2 * M + 2 * (1/4/((i:ℝ) + 1)))
          measure_Ioc_lt_top.ne
          ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
        calc
          ‖‖u x‖^2‖ = ‖u x‖^2 := Real.norm_of_nonneg (sq_nonneg _)
          _ ≤ 2 * M + 2 * (1/4/((i:ℝ) + 1)) := by linarith [hdom x hx, hsup k x]
      refine ⟨hui, ?_⟩
      have hconst : IntegrableOn (fun _ : ℝ => 1/4/((i:ℝ) + 1))
          (Set.Ioc (-(i:ℝ)) (i:ℝ)) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hgen : (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖u x‖^2) ≤
          2 * (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖f k x‖^2) +
            2 * ∫ _ in Set.Ioc (-(i:ℝ)) (i:ℝ), (1/4/((i:ℝ) + 1)) :=
        integral_le_two_mul_add_two_mul hui (hfint k).integrableOn hconst
          (ae_restrict_of_forall_mem measurableSet_Ioc hdom)
      have hc : (∫ _ in Set.Ioc (-(i:ℝ)) (i:ℝ), (1/4/((i:ℝ) + 1))) =
          1/4/((i:ℝ) + 1) * (2 * (i:ℝ)) := setIntegral_Ioc_neg_nat_const i _
      have hk1 : (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖f k x‖^2) ≤ ∫ x, ‖f k x‖^2 :=
        setIntegral_le_integral (hfint k) (Filter.Eventually.of_forall fun x => sq_nonneg _)
      have hηS : 1/4/((i:ℝ) + 1) * ((i:ℝ) + 1) = 1/4 := div_mul_cancel₀ _ hS.ne'
      have hsmall : 1/4/((i:ℝ) + 1) * (2 * (i:ℝ)) ≤ 1/2 := by nlinarith [hη.le, hηS]
      linarith [hmass k]
    exact hcov.integrable_of_integral_bounded_of_nonneg_ae _ (fun i => (key i).1)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun i => (key i).2)
  have hu2 : MemLp u 2 volume := (memLp_two_iff_integrable_sq_norm hmeas).mpr huint
  -- the sequence is Cauchy for the integrated squared distance
  have hcauchy : ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ x, ‖f n x - f k x‖^2) ≤ ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := htight (ε/8) (by positivity)
    have hS : (0:ℝ) < (m:ℝ) + 1 := by positivity
    have hη : (0:ℝ) < ε/32/((m:ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hloc2 m _ hη)
    refine ⟨N, fun n hn k hk => ?_⟩
    have hint : Integrable (fun x => ‖f n x - f k x‖^2) volume :=
      ((hmem n).sub (hmem k)).integrable_norm_pow (p := 2) (by decide)
    have hsplit : (∫ x, ‖f n x - f k x‖^2) ≤
        (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, ‖f n x - f k x‖^2) +
          ∫ x in Set.Ioc (-(m:ℝ)) (m:ℝ), ‖f n x - f k x‖^2 :=
      integral_le_tail_add_middle hint (fun x => sq_nonneg _) m
    have htl : (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, ‖f n x - f k x‖^2) ≤
        2 * (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, ‖f n x‖^2) +
          2 * ∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, ‖f k x‖^2 :=
      integral_le_two_mul_add_two_mul hint.integrableOn (hfint n).integrableOn
        (hfint k).integrableOn
        (Filter.Eventually.of_forall fun x =>
          sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) (norm_sub_le _ _))
    have hmd : (∫ x in Set.Ioc (-(m:ℝ)) (m:ℝ), ‖f n x - f k x‖^2) ≤
        (4 * (ε/32/((m:ℝ) + 1))) * (2 * (m:ℝ)) := by
      refine setIntegral_Ioc_neg_nat_le m hint.integrableOn fun x hx => ?_
      change ‖f n x - f k x‖^2 ≤ 4 * (ε/32/((m:ℝ) + 1))
      have h := norm_sub_sq_le_two_mul (f n x) (f k x) (u x)
      linarith [hN n hn x hx, hN k hk x hx]
    have hηS : ε/32/((m:ℝ) + 1) * ((m:ℝ) + 1) = ε/32 := div_mul_cancel₀ _ hS.ne'
    have hsmall : (4 * (ε/32/((m:ℝ) + 1))) * (2 * (m:ℝ)) ≤ ε/4 := by
      nlinarith [hη.le, hηS]
    linarith [hm n, hm k]
  refine ⟨hu2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy (ε/8) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hint : Integrable (fun x => ‖f n x - u x‖^2) volume :=
    ((hmem n).sub hu2).integrable_norm_pow (p := 2) (by decide)
  have hle : (∫ x, ‖f n x - u x‖^2) ≤ ε/2 := by
    refine le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hint) fun i => ?_
    change (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖f n x - u x‖^2) ≤ ε/2
    have hS : (0:ℝ) < (i:ℝ) + 1 := by positivity
    have hη : (0:ℝ) < ε/16/((i:ℝ) + 1) := by positivity
    obtain ⟨k, hk, hkN⟩ := ((hloc2 i _ hη).and (eventually_ge_atTop N)).exists
    have hkint : Integrable (fun x => ‖f n x - f k x‖^2) volume :=
      ((hmem n).sub (hmem k)).integrable_norm_pow (p := 2) (by decide)
    have hdom : ∀ x ∈ Set.Ioc (-(i:ℝ)) (i:ℝ),
        ‖f n x - u x‖^2 ≤ 2 * ‖f n x - f k x‖^2 + 2 * (ε/16/((i:ℝ) + 1)) := by
      intro x hx
      have h := norm_sub_sq_le_through (f n x) (f k x) (u x)
      linarith [hk x hx]
    have hconst : IntegrableOn (fun _ : ℝ => ε/16/((i:ℝ) + 1))
        (Set.Ioc (-(i:ℝ)) (i:ℝ)) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hgen : (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖f n x - u x‖^2) ≤
        2 * (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖f n x - f k x‖^2) +
          2 * ∫ _ in Set.Ioc (-(i:ℝ)) (i:ℝ), (ε/16/((i:ℝ) + 1)) :=
      integral_le_two_mul_add_two_mul hint.integrableOn hkint.integrableOn hconst
        (ae_restrict_of_forall_mem measurableSet_Ioc hdom)
    have hc : (∫ _ in Set.Ioc (-(i:ℝ)) (i:ℝ), (ε/16/((i:ℝ) + 1))) =
        ε/16/((i:ℝ) + 1) * (2 * (i:ℝ)) := setIntegral_Ioc_neg_nat_const i _
    have hk1 : (∫ x in Set.Ioc (-(i:ℝ)) (i:ℝ), ‖f n x - f k x‖^2) ≤
        ∫ x, ‖f n x - f k x‖^2 :=
      setIntegral_le_integral hkint (Filter.Eventually.of_forall fun x => sq_nonneg _)
    have hηS : ε/16/((i:ℝ) + 1) * ((i:ℝ) + 1) = ε/16 := div_mul_cancel₀ _ hS.ne'
    have hsmall : ε/16/((i:ℝ) + 1) * (2 * (i:ℝ)) ≤ ε/8 := by nlinarith [hη.le, hηS]
    linarith [hN n hn k hkN]
  have h0 : 0 ≤ ∫ x, ‖f n x - u x‖^2 := integral_nonneg fun x => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- The centered step function obeys the bound of the grid nodes. -/
theorem osc_centered_step_norm_sq_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {C : ℝ} (hm : (1/(d:ℝ)) * ∑ i, ‖b i‖^2 ≤ 1)
    (hC : oscForm d b ≤ C) (x : ℝ) : ‖oscCenteredStep b x‖^2 ≤ 2 * (1 + C) := by
  by_cases h : x ∈ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2)
  · have e : oscCenteredStep b x = oscPhysicalStep b x := by
      unfold oscCenteredStep
      exact ite_eq_left h
    rw [e]
    unfold oscPhysicalStep
    exact osc_node_norm_sq_le hd b _ hm hC
  · have e : oscCenteredStep b x = 0 := by
      unfold oscCenteredStep
      exact ite_eq_right h
    have h0 := osc_node_norm_sq_le hd b 0 hm hC
    rw [e, norm_zero]
    nlinarith [sq_nonneg ‖b 0‖]

/-- The tails of the centered step functions are small uniformly in the grid. -/
theorem osc_centered_step_tight (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n,
      (∫ x in {x : ℝ | (m:ℝ) ≤ |x|}, ‖oscCenteredStep (b n) x‖^2) ≤ ε := by
  have hC0 : 0 ≤ C := by
    have hkin := (kinetic_le_oscForm (b 0)).trans (hC 0)
    exact le_trans (by positivity) hkin
  have h8 : (0:ℝ) < 8 * ε := by positivity
  have hq : 0 ≤ C / (8 * ε) := div_nonneg hC0 h8.le
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (8 * ε) + 2)
  have hR : (1:ℝ) < (N:ℝ) := by linarith
  have ht1 : (1:ℝ) ≤ (N:ℝ) - 1 := by linarith
  have htq : C / (8 * ε) ≤ (N:ℝ) - 1 := by linarith
  have hC8 : C ≤ ((N:ℝ) - 1) * (8 * ε) := (div_le_iff₀ h8).mp htq
  have hpos : 0 < 8 * ((N:ℝ) - 1)^2 := mul_pos (by norm_num) (pow_pos (by linarith) 2)
  have hbound : C / (8 * ((N:ℝ) - 1)^2) ≤ ε := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hε.le (zero_le_one.trans ht1)) (sub_nonneg.mpr ht1)]
  exact ⟨N, fun n =>
    (osc_centered_physical_tail_le (hd n) (b n) hR (hC n)).trans hbound⟩

/-- L4g2. Along the subsequence of `osc_centered_step_local_limit`, the limit
is square integrable and the centered step functions converge to it in L²(ℝ):
the integral of the squared distance tends to zero. -/
theorem osc_centered_step_L2_limit (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (hg : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C)
    (hm : ∀ n, (1/(d n:ℝ)) * ∑ j, ‖b n j‖^2 ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → ℂ,
      (∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-(m:ℝ)) (m:ℝ),
        dist (oscPhysicalInterp (b (φ n)) x) (u x) < ε ∧
        dist (oscCenteredStep (b (φ n)) x) (u x) < ε) ∧
      MemLp u 2 volume ∧
      Tendsto (fun n => ∫ x, ‖oscCenteredStep (b (φ n)) x - u x‖^2) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, u, hu⟩ := osc_centered_step_local_limit d hd hg b hC hm
  have hlim := l2_limit_of_local_uniform_of_tight
    (f := fun n => oscCenteredStep (b (φ n))) (u := u) (M := 2 * (1 + C))
    (fun m ε hε => (hu m ε hε).mono fun n h x hx => (h x hx).2)
    (fun n => osc_centered_step_memLp (b (φ n)))
    (fun n x => osc_centered_step_norm_sq_le (hd (φ n)) (b (φ n)) (hm (φ n)) (hC (φ n)) x)
    (fun ε hε => by
      obtain ⟨m, hm'⟩ := osc_centered_step_tight d hd b hC hε
      exact ⟨m, fun n => hm' (φ n)⟩)
  exact ⟨φ, hφ, u, hu, hlim.1, hlim.2⟩

end BLT

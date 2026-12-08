module

public import BLTAudit.Basic

@[expose] public section

/-!
# L4h2a. The quadratic B-spline

The hat function `hatFn t = max 0 (1 − |t|)` and the quadratic B-spline
`quadSpline s = ∫_{s−1}^{s} hatFn`, the building block of the transfer of grid vectors to the
continuum test class of L4f4 (roadmap item L4h2, transfer route).

Proved here:
* `hatFn` is continuous, takes values in `[0, 1]` and vanishes for `|t| ≥ 1`
  (`continuous_hatFn`, `hatFn_nonneg`, `hatFn_le_one`, `hatFn_eq_zero`, `hatFn_ne_zero`);
* `quadSpline` is `C¹` with derivative `hatFn s − hatFn (s − 1)` (`hasDerivAt_quadSpline`,
  `deriv_quadSpline`, `contDiff_quadSpline`, `continuous_quadSpline`), takes values in `[0, 1]`
  and vanishes off `(−1, 2)` (`quadSpline_nonneg`, `quadSpline_le_one`, `quadSpline_eq_zero`,
  `quadSpline_ne_zero`, `hasCompactSupport_quadSpline`);
* explicit values: `quadSpline s = (1 + s)²/2` on `[−1, 0]`, `1/2 + s − s²` on `[0, 1]`,
  `(2 − s)²/2` on `[1, 2]` (`quadSpline_eq_left`, `quadSpline_eq_mid`, `quadSpline_eq_right`);
* integrals over `ℝ`: `∫ hatFn = ∫ quadSpline = 1`, and `1/d` after the substitution
  `x ↦ d x − a` for `d > 0` (`integral_hatFn`, `integral_quadSpline`, `integral_hatFn_affine`,
  `integral_quadSpline_affine`);
* partitions of unity: `∑_{m=a}^{b} hatFn (s − m) ≤ 1`, `∑_{m=a}^{b} quadSpline (s − m) ≤ 1`, and
  `∑_{m=a}^{b} quadSpline (s − m) = 1` when `a + 1 ≤ s ≤ b` (`sum_hatFn_le_one`,
  `sum_quadSpline_le_one`, `sum_quadSpline_eq_one`).

The proofs go through the primitive `hatPrim x = ∫_0^x hatFn` (explicit on `(−∞, −1]`, `[−1, 0]`,
`[0, 1]`, `[1, ∞)`, with values in `[−1/2, 1/2]`), the identity
`hatFn t = hatFnCdf t − hatFnCdf (t − 1)` with `hatFnCdf t = max 0 (min 1 (t + 1))`, and a
telescoping lemma for sums over `Finset.Icc a b ⊆ ℤ`.

Not proved here: anything about the spline sums `∑ c_m χ (d x − m)` (File C,
`BLTAudit/SplineTransfer.lean`), the transfer of grid vectors, the lower limits `OscLowerLimitsHyp`
(L4h2) or the gap (L4h3); nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open MeasureTheory

/-- The hat function `max 0 (1 − |t|)`. -/
def hatFn (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- The quadratic B-spline `χ s = ∫_{s−1}^{s} hatFn`, supported in `[−1, 2]`. -/
def quadSpline (s : ℝ) : ℝ := ∫ t in (s - 1)..s, hatFn t

/-! ### The hat function -/

/-- The hat function is continuous. -/
theorem continuous_hatFn : Continuous hatFn := by
  show Continuous (fun t : ℝ => max 0 (1 - |t|))
  first
    | fun_prop
    | exact continuous_const.max (continuous_const.fun_sub continuous_id.abs)
    | exact continuous_const.max (continuous_const.sub continuous_abs)

/-- The hat function is nonnegative. -/
theorem hatFn_nonneg (t : ℝ) : 0 ≤ hatFn t := by
  unfold hatFn
  exact le_max_left _ _

/-- The hat function is at most `1`. -/
theorem hatFn_le_one (t : ℝ) : hatFn t ≤ 1 := by
  unfold hatFn
  exact max_le zero_le_one (by linarith [abs_nonneg t])

/-- The hat function vanishes for `|t| ≥ 1`. -/
theorem hatFn_eq_zero {t : ℝ} (h : 1 ≤ |t|) : hatFn t = 0 := by
  unfold hatFn
  exact max_eq_left (by linarith)

/-- Where the hat function does not vanish, `|t| < 1`. -/
theorem hatFn_ne_zero {t : ℝ} (h : hatFn t ≠ 0) : |t| < 1 := by
  by_contra hc
  exact h (hatFn_eq_zero (not_lt.mp hc))

/-- `hatFn t = 1 + t` on `[−1, 0]`. -/
theorem hatFn_of_nonpos {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) : hatFn t = 1 + t := by
  unfold hatFn
  have h3 : |t| = -t := abs_of_nonpos h2
  have h4 : max 0 (1 - |t|) = 1 - |t| := max_eq_right (by linarith)
  rw [h4, h3]
  ring

/-- `hatFn t = 1 − t` on `[0, 1]`. -/
theorem hatFn_of_nonneg {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : hatFn t = 1 - t := by
  unfold hatFn
  have h3 : |t| = t := abs_of_nonneg h1
  have h4 : max 0 (1 - |t|) = 1 - |t| := max_eq_right (by linarith)
  rw [h4, h3]

/-- The hat function has compact support (in `[−1, 1]`). -/
theorem hasCompactSupport_hatFn : HasCompactSupport hatFn := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
  intro t ht
  apply hatFn_eq_zero
  by_contra hc
  apply ht
  have hlt : |t| < 1 := not_le.mp hc
  rw [abs_lt] at hlt
  exact Set.mem_Icc.mpr ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-! ### The cumulative function of the hat: `hatFn t = hatFnCdf t − hatFnCdf (t − 1)` -/

/-- `hatFnCdf t = max 0 (min 1 (t + 1))`, so that `hatFn t = hatFnCdf t − hatFnCdf (t − 1)`. -/
def hatFnCdf (t : ℝ) : ℝ := max 0 (min 1 (t + 1))

theorem hatFnCdf_nonneg (t : ℝ) : 0 ≤ hatFnCdf t := by
  unfold hatFnCdf
  exact le_max_left _ _

theorem hatFnCdf_le_one (t : ℝ) : hatFnCdf t ≤ 1 := by
  unfold hatFnCdf
  exact max_le zero_le_one (min_le_left _ _)

theorem hatFnCdf_of_le {t : ℝ} (h : t ≤ -1) : hatFnCdf t = 0 := by
  unfold hatFnCdf
  have h1 : min 1 (t + 1) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
  exact max_eq_left h1

theorem hatFnCdf_of_mem {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) : hatFnCdf t = t + 1 := by
  unfold hatFnCdf
  have h3 : min 1 (t + 1) = t + 1 := min_eq_right (by linarith)
  rw [h3]
  exact max_eq_right (by linarith)

theorem hatFnCdf_of_nonneg {t : ℝ} (h : 0 ≤ t) : hatFnCdf t = 1 := by
  unfold hatFnCdf
  have h3 : min 1 (t + 1) = 1 := min_eq_left (by linarith)
  rw [h3]
  exact max_eq_right zero_le_one

/-- `hatFn t = hatFnCdf t − hatFnCdf (t − 1)`. -/
theorem hatFn_eq_cdf_sub (t : ℝ) : hatFn t = hatFnCdf t - hatFnCdf (t - 1) := by
  rcases le_total t (-1) with h1 | h1
  · have e1 := hatFn_eq_zero (t := t) (by linarith [neg_le_abs t])
    have e2 := hatFnCdf_of_le h1
    have e3 := hatFnCdf_of_le (t := t - 1) (by linarith)
    linarith
  rcases le_total t 0 with h2 | h2
  · have e1 := hatFn_of_nonpos h1 h2
    have e2 := hatFnCdf_of_mem h1 h2
    have e3 := hatFnCdf_of_le (t := t - 1) (by linarith)
    linarith
  rcases le_total t 1 with h3 | h3
  · have e1 := hatFn_of_nonneg h2 h3
    have e2 := hatFnCdf_of_nonneg h2
    have e3 := hatFnCdf_of_mem (t := t - 1) (by linarith) (by linarith)
    linarith
  · have e1 := hatFn_eq_zero (t := t) (by linarith [le_abs_self t])
    have e2 := hatFnCdf_of_nonneg h2
    have e3 := hatFnCdf_of_nonneg (t := t - 1) (by linarith)
    linarith

/-! ### The primitive `hatPrim x = ∫_0^x hatFn` -/

/-- The primitive `hatPrim x = ∫_0^x hatFn`. -/
def hatPrim (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, hatFn t

/-- `∫_u^v hatFn = hatPrim v − hatPrim u`. -/
theorem hatFn_intervalIntegral_eq_prim (u v : ℝ) :
    ∫ t in u..v, hatFn t = hatPrim v - hatPrim u := by
  have h := intervalIntegral.integral_interval_sub_left (μ := MeasureTheory.volume)
    (continuous_hatFn.intervalIntegrable 0 v) (continuous_hatFn.intervalIntegrable 0 u)
  unfold hatPrim
  exact h.symm

/-- `∫_u^v hatFn = 0` when `|t| ≥ 1` on `[u, v]`. -/
theorem hatFn_intervalIntegral_eq_zero {u v : ℝ} (h : ∀ t ∈ Set.uIcc u v, 1 ≤ |t|) :
    ∫ t in u..v, hatFn t = 0 := by
  have hcongr : ∫ t in u..v, hatFn t = ∫ _t in u..v, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hatFn_eq_zero (h t ht)
  rw [hcongr]
  first
    | exact intervalIntegral.integral_zero
    | simp

/-- `∫_u^v (α + β t + γ t²) dt`. -/
theorem quadSpline_integral_poly (α β γ u v : ℝ) :
    ∫ t in u..v, (α + β * t + γ * t ^ 2) =
      (α * v + β / 2 * v ^ 2 + γ / 3 * v ^ 3) - (α * u + β / 2 * u ^ 2 + γ / 3 * u ^ 3) := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun x : ℝ => α * x + β / 2 * x ^ 2 + γ / 3 * x ^ 3) (α + β * x + γ * x ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).const_mul α).add ((hasDerivAt_pow 2 x).const_mul (β / 2))
    have h2 := h1.add ((hasDerivAt_pow 3 x).const_mul (γ / 3))
    exact h2.congr_deriv (by norm_num <;> ring)
  have hint : IntervalIntegrable (fun x : ℝ => α + β * x + γ * x ^ 2) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun x : ℝ => α + β * x + γ * x ^ 2).intervalIntegrable u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  first
    | done
    | rfl
    | (beta_reduce; ring)
    | ring
    | (norm_num; ring)
    | norm_num

/-- `hatPrim x = x + x²/2` on `[−1, 0]`. -/
theorem hatPrim_of_neg {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 0) : hatPrim x = x + x ^ 2 / 2 := by
  have hcongr : ∫ t in (0 : ℝ)..x, hatFn t = ∫ t in (0 : ℝ)..x, (1 + 1 * t + 0 * t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_ge h2] at ht
    have ht1 : x ≤ t := ht.1
    have ht2 : t ≤ 0 := ht.2
    show hatFn t = 1 + 1 * t + 0 * t ^ 2
    rw [hatFn_of_nonpos (t := t) (by linarith) ht2]
    ring
  unfold hatPrim
  rw [hcongr, quadSpline_integral_poly]
  ring

/-- `hatPrim x = x − x²/2` on `[0, 1]`. -/
theorem hatPrim_of_pos {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) : hatPrim x = x - x ^ 2 / 2 := by
  have hcongr : ∫ t in (0 : ℝ)..x, hatFn t = ∫ t in (0 : ℝ)..x, (1 + (-1) * t + 0 * t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h1] at ht
    have ht1 : 0 ≤ t := ht.1
    have ht2 : t ≤ x := ht.2
    show hatFn t = 1 + (-1) * t + 0 * t ^ 2
    rw [hatFn_of_nonneg (t := t) ht1 (by linarith)]
    ring
  unfold hatPrim
  rw [hcongr, quadSpline_integral_poly]
  ring

theorem hatPrim_one : hatPrim 1 = 1 / 2 := by
  rw [hatPrim_of_pos (x := 1) (by norm_num) (le_refl 1)]
  norm_num

theorem hatPrim_neg_one : hatPrim (-1) = -1 / 2 := by
  rw [hatPrim_of_neg (x := -1) (le_refl (-1)) (by norm_num)]
  norm_num

/-- `hatPrim x = 1/2` for `x ≥ 1`. -/
theorem hatPrim_of_ge {x : ℝ} (h : 1 ≤ x) : hatPrim x = 1 / 2 := by
  have h0 : ∫ t in (1 : ℝ)..x, hatFn t = 0 := by
    apply hatFn_intervalIntegral_eq_zero
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    have ht1 : 1 ≤ t := ht.1
    linarith [le_abs_self t]
  have h1 := hatFn_intervalIntegral_eq_prim 1 x
  have h2 := hatPrim_one
  linarith

/-- `hatPrim x = −1/2` for `x ≤ −1`. -/
theorem hatPrim_of_le {x : ℝ} (h : x ≤ -1) : hatPrim x = -1 / 2 := by
  have h0 : ∫ t in x..(-1 : ℝ), hatFn t = 0 := by
    apply hatFn_intervalIntegral_eq_zero
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    have ht2 : t ≤ -1 := ht.2
    linarith [neg_le_abs t]
  have h1 := hatFn_intervalIntegral_eq_prim x (-1)
  have h2 := hatPrim_neg_one
  linarith

/-- `hatPrim x ≤ 1/2`. -/
theorem hatPrim_le_half (x : ℝ) : hatPrim x ≤ 1 / 2 := by
  rcases le_total x (-1) with h1 | h1
  · have e := hatPrim_of_le h1
    linarith
  rcases le_total x 0 with h2 | h2
  · have e := hatPrim_of_neg h1 h2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -x) (by linarith : (0 : ℝ) ≤ x + 1)]
  rcases le_total x 1 with h3 | h3
  · have e := hatPrim_of_pos h2 h3
    nlinarith [sq_nonneg (x - 1)]
  · have e := hatPrim_of_ge h3
    linarith

/-- `hatPrim x ≥ −1/2`. -/
theorem neg_half_le_hatPrim (x : ℝ) : -1 / 2 ≤ hatPrim x := by
  rcases le_total x (-1) with h1 | h1
  · have e := hatPrim_of_le h1
    linarith
  rcases le_total x 0 with h2 | h2
  · have e := hatPrim_of_neg h1 h2
    nlinarith [sq_nonneg (x + 1)]
  rcases le_total x 1 with h3 | h3
  · have e := hatPrim_of_pos h2 h3
    nlinarith [mul_nonneg h2 (by linarith : (0 : ℝ) ≤ 1 - x)]
  · have e := hatPrim_of_ge h3
    linarith

/-- The derivative of the primitive is the hat function. -/
theorem hatPrim_hasDerivAt (u : ℝ) : HasDerivAt hatPrim (hatFn u) u :=
  (continuous_hatFn.integral_hasStrictDerivAt 0 u).hasDerivAt

/-! ### The quadratic B-spline -/

/-- `quadSpline s = hatPrim s − hatPrim (s − 1)`. -/
theorem quadSpline_eq_prim_sub (s : ℝ) : quadSpline s = hatPrim s - hatPrim (s - 1) := by
  unfold quadSpline
  exact hatFn_intervalIntegral_eq_prim (s - 1) s

/-- The B-spline has derivative `hatFn s − hatFn (s − 1)`. -/
theorem hasDerivAt_quadSpline (s : ℝ) : HasDerivAt quadSpline (hatFn s - hatFn (s - 1)) s := by
  have h1 : HasDerivAt hatPrim (hatFn s) s := hatPrim_hasDerivAt s
  have h2 : HasDerivAt (fun x => hatPrim (x - 1)) (hatFn (s - 1)) s :=
    HasDerivAt.comp_sub_const s 1 (hatPrim_hasDerivAt (s - 1))
  have heq : quadSpline = fun x => hatPrim x - hatPrim (x - 1) := funext quadSpline_eq_prim_sub
  rw [heq]
  first
    | exact h1.fun_sub h2
    | exact h1.sub h2

/-- The derivative of the B-spline. -/
theorem deriv_quadSpline : deriv quadSpline = fun s => hatFn s - hatFn (s - 1) := by
  funext s
  exact (hasDerivAt_quadSpline s).deriv

/-- The B-spline is `C¹`. -/
theorem contDiff_quadSpline : ContDiff ℝ 1 quadSpline := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_quadSpline s).differentiableAt, ?_⟩
  rw [deriv_quadSpline]
  have hc1 : Continuous fun x : ℝ => x - 1 := by fun_prop
  have hc2 : Continuous fun x : ℝ => hatFn (x - 1) := continuous_hatFn.comp hc1
  first
    | exact continuous_hatFn.fun_sub hc2
    | exact continuous_hatFn.sub hc2
    | exact Continuous.sub continuous_hatFn hc2

/-- The B-spline is continuous. -/
theorem continuous_quadSpline : Continuous quadSpline :=
  contDiff_quadSpline.continuous

/-- The B-spline is nonnegative. -/
theorem quadSpline_nonneg (s : ℝ) : 0 ≤ quadSpline s := by
  unfold quadSpline
  exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => hatFn_nonneg t)

/-- The B-spline is at most `1`. -/
theorem quadSpline_le_one (s : ℝ) : quadSpline s ≤ 1 := by
  have e := quadSpline_eq_prim_sub s
  have h1 := hatPrim_le_half s
  have h2 := neg_half_le_hatPrim (s - 1)
  linarith

/-- The B-spline vanishes off `(−1, 2)`. -/
theorem quadSpline_eq_zero {s : ℝ} (h : s ≤ -1 ∨ 2 ≤ s) : quadSpline s = 0 := by
  unfold quadSpline
  apply hatFn_intervalIntegral_eq_zero
  intro t ht
  rw [Set.uIcc_of_le (show s - 1 ≤ s by linarith)] at ht
  have ht1 : s - 1 ≤ t := ht.1
  have ht2 : t ≤ s := ht.2
  rcases h with h | h
  · linarith [neg_le_abs t]
  · linarith [le_abs_self t]

/-- Where the B-spline does not vanish, `−1 < s < 2`. -/
theorem quadSpline_ne_zero {s : ℝ} (h : quadSpline s ≠ 0) : -1 < s ∧ s < 2 := by
  by_contra hc
  apply h
  apply quadSpline_eq_zero
  by_cases h1 : s ≤ -1
  · exact Or.inl h1
  · right
    by_contra h2
    exact hc ⟨not_le.mp h1, not_le.mp h2⟩

/-- The B-spline has compact support (in `[−1, 2]`). -/
theorem hasCompactSupport_quadSpline : HasCompactSupport quadSpline := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2))
  intro x hx
  apply quadSpline_eq_zero
  by_contra hc
  push_neg at hc
  exact hx (Set.mem_Icc.mpr ⟨hc.1.le, hc.2.le⟩)

/-- `quadSpline s = (1 + s)²/2` on `[−1, 0]`. -/
theorem quadSpline_eq_left {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ 0) : quadSpline s = (1 + s) ^ 2 / 2 := by
  have e := quadSpline_eq_prim_sub s
  have e1 := hatPrim_of_neg h1 h2
  have e2 := hatPrim_of_le (x := s - 1) (by linarith)
  rw [e, e1, e2]
  ring

/-- `quadSpline s = 1/2 + s − s²` on `[0, 1]`. -/
theorem quadSpline_eq_mid {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 1) : quadSpline s = 1 / 2 + s - s ^ 2 := by
  have e := quadSpline_eq_prim_sub s
  have e1 := hatPrim_of_pos h1 h2
  have e2 := hatPrim_of_neg (x := s - 1) (by linarith) (by linarith)
  rw [e, e1, e2]
  ring

/-- `quadSpline s = (2 − s)²/2` on `[1, 2]`. -/
theorem quadSpline_eq_right {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : quadSpline s = (2 - s) ^ 2 / 2 := by
  have e := quadSpline_eq_prim_sub s
  have e1 := hatPrim_of_ge h1
  have e2 := hatPrim_of_pos (x := s - 1) (by linarith) (by linarith)
  rw [e, e1, e2]
  ring

/-! ### Integrals over the real line -/

/-- `∫_u^v hatFn = ∫_ℝ hatFn` when `u ≤ −1` and `1 ≤ v`. -/
theorem hatFn_intervalIntegral_eq_integral {u v : ℝ} (hu : u ≤ -1) (hv : 1 ≤ v) :
    ∫ t in u..v, hatFn t = ∫ t, hatFn t := by
  rw [intervalIntegral.integral_of_le (show u ≤ v by linarith)]
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  apply hatFn_eq_zero
  by_contra hc
  apply ht
  have hlt : |t| < 1 := not_le.mp hc
  rw [abs_lt] at hlt
  exact Set.mem_Ioc.mpr ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-- `∫_{−1}^{1} hatFn = 1`. -/
theorem hatFn_integral_neg_one_one : ∫ t in (-1 : ℝ)..1, hatFn t = 1 := by
  rw [hatFn_intervalIntegral_eq_prim, hatPrim_one, hatPrim_neg_one]
  norm_num

/-- The hat function has integral `1`. -/
theorem integral_hatFn : ∫ t, hatFn t = 1 := by
  have h := hatFn_intervalIntegral_eq_integral (u := -1) (v := 1) (by norm_num) (by norm_num)
  rw [← h]
  exact hatFn_integral_neg_one_one

/-- `∫_{−1}^{2} quadSpline = ∫_ℝ quadSpline`. -/
theorem quadSpline_intervalIntegral_eq_integral :
    ∫ s in (-1 : ℝ)..2, quadSpline s = ∫ s, quadSpline s := by
  rw [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 2 by norm_num)]
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply quadSpline_eq_zero
  by_contra hc
  push_neg at hc
  exact hs (Set.mem_Ioc.mpr ⟨hc.1, hc.2.le⟩)

theorem quadSpline_integral_left :
    ∫ s in (-1 : ℝ)..0, quadSpline s = ∫ s in (-1 : ℝ)..0, (1 / 2 + 1 * s + 1 / 2 * s ^ 2) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 0 by norm_num)] at hs
  have hs1 : -1 ≤ s := hs.1
  have hs2 : s ≤ 0 := hs.2
  show quadSpline s = 1 / 2 + 1 * s + 1 / 2 * s ^ 2
  rw [quadSpline_eq_left hs1 hs2]
  ring

theorem quadSpline_integral_mid :
    ∫ s in (0 : ℝ)..1, quadSpline s = ∫ s in (0 : ℝ)..1, (1 / 2 + 1 * s + (-1) * s ^ 2) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
  have hs1 : 0 ≤ s := hs.1
  have hs2 : s ≤ 1 := hs.2
  show quadSpline s = 1 / 2 + 1 * s + (-1) * s ^ 2
  rw [quadSpline_eq_mid hs1 hs2]
  ring

theorem quadSpline_integral_right :
    ∫ s in (1 : ℝ)..2, quadSpline s = ∫ s in (1 : ℝ)..2, (2 + (-2) * s + 1 / 2 * s ^ 2) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (show (1 : ℝ) ≤ 2 by norm_num)] at hs
  have hs1 : 1 ≤ s := hs.1
  have hs2 : s ≤ 2 := hs.2
  show quadSpline s = 2 + (-2) * s + 1 / 2 * s ^ 2
  rw [quadSpline_eq_right hs1 hs2]
  ring

/-- The B-spline has integral `1`. -/
theorem integral_quadSpline : ∫ s, quadSpline s = 1 := by
  rw [← quadSpline_intervalIntegral_eq_integral]
  have hi : ∀ u v : ℝ, IntervalIntegrable quadSpline MeasureTheory.volume u v :=
    fun u v => continuous_quadSpline.intervalIntegrable u v
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi (-1) 1) (hi 1 2)
  rw [← hsplit2, ← hsplit1, quadSpline_integral_left, quadSpline_integral_mid,
    quadSpline_integral_right, quadSpline_integral_poly, quadSpline_integral_poly,
    quadSpline_integral_poly]
  norm_num

/-- `∫ hatFn (d x − a) dx = 1/d` for `d > 0`. -/
theorem integral_hatFn_affine {d : ℝ} (hd : 0 < d) (a : ℝ) : ∫ x, hatFn (d * x - a) = 1 / d := by
  have h1 : ∫ x, hatFn (d * x - a) = |d⁻¹| • ∫ y, hatFn (y - a) :=
    MeasureTheory.Measure.integral_comp_mul_left (fun y => hatFn (y - a)) d
  have h2 : ∫ y, hatFn (y - a) = ∫ y, hatFn y :=
    MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume) (fun y => hatFn y) a
  rw [h1, h2, integral_hatFn, abs_of_pos (inv_pos.mpr hd)]
  first
    | (rw [smul_eq_mul, mul_one, one_div]; done)
    | (simp only [smul_eq_mul, mul_one, one_div]; done)
    | simp

/-- `∫ quadSpline (d x − a) dx = 1/d` for `d > 0`. -/
theorem integral_quadSpline_affine {d : ℝ} (hd : 0 < d) (a : ℝ) :
    ∫ x, quadSpline (d * x - a) = 1 / d := by
  have h1 : ∫ x, quadSpline (d * x - a) = |d⁻¹| • ∫ y, quadSpline (y - a) :=
    MeasureTheory.Measure.integral_comp_mul_left (fun y => quadSpline (y - a)) d
  have h2 : ∫ y, quadSpline (y - a) = ∫ y, quadSpline y :=
    MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume) (fun y => quadSpline y) a
  rw [h1, h2, integral_quadSpline, abs_of_pos (inv_pos.mpr hd)]
  first
    | (rw [smul_eq_mul, mul_one, one_div]; done)
    | (simp only [smul_eq_mul, mul_one, one_div]; done)
    | simp

/-! ### Partitions of unity -/

/-- Telescoping over `Finset.Icc a (a + n) ⊆ ℤ`. -/
theorem quadSpline_telescope (F : ℝ → ℝ) (a : ℤ) (s : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc a (a + (n : ℤ)), (F (s - m) - F (s - m - 1)) =
      F (s - a) - F (s - ((a + (n : ℤ) : ℤ) : ℝ) - 1) := by
  induction n with
  | zero =>
    first
      | (simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]; done)
      | simp
  | succ n ih =>
    have hset : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (n : ℤ))) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : a + ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (n : ℤ)) := by
      intro hmem
      rw [Finset.mem_Icc] at hmem
      omega
    have hcast : s - ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) = s - ((a + (n : ℤ) : ℤ) : ℝ) - 1 := by
      push_cast
      ring
    rw [hset, Finset.sum_insert hnot, ih, hcast]
    ring

/-- Telescoping over `Finset.Icc a b ⊆ ℤ` for `a ≤ b`. -/
theorem quadSpline_sum_Icc_telescope (F : ℝ → ℝ) {a b : ℤ} (hab : a ≤ b) (s : ℝ) :
    ∑ m ∈ Finset.Icc a b, (F (s - m) - F (s - m - 1)) = F (s - a) - F (s - b - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + (n : ℤ) :=
    ⟨(b - a).toNat, by rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ b - a by omega)]; ring⟩
  exact quadSpline_telescope F a s n

/-- The integer translates of the hat function sum to at most `1`. -/
theorem sum_hatFn_le_one (a b : ℤ) (s : ℝ) : ∑ m ∈ Finset.Icc a b, hatFn (s - m) ≤ 1 := by
  by_cases hab : a ≤ b
  · have h : ∀ m ∈ Finset.Icc a b, hatFn (s - m) = hatFnCdf (s - m) - hatFnCdf (s - m - 1) :=
      fun m _ => hatFn_eq_cdf_sub (s - m)
    rw [Finset.sum_congr rfl h, quadSpline_sum_Icc_telescope hatFnCdf hab s]
    have h1 := hatFnCdf_le_one (s - a)
    have h2 := hatFnCdf_nonneg (s - b - 1)
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    norm_num

/-- `∑_{m=a}^{b} quadSpline (s − m) = hatPrim (s − a) − hatPrim (s − b − 1)` for `a ≤ b`. -/
theorem sum_quadSpline_eq_prim {a b : ℤ} (hab : a ≤ b) (s : ℝ) :
    ∑ m ∈ Finset.Icc a b, quadSpline (s - m) = hatPrim (s - a) - hatPrim (s - b - 1) := by
  have h : ∀ m ∈ Finset.Icc a b, quadSpline (s - m) = hatPrim (s - m) - hatPrim (s - m - 1) :=
    fun m _ => quadSpline_eq_prim_sub (s - m)
  rw [Finset.sum_congr rfl h]
  exact quadSpline_sum_Icc_telescope hatPrim hab s

/-- The integer translates of the B-spline sum to at most `1`. -/
theorem sum_quadSpline_le_one (a b : ℤ) (s : ℝ) : ∑ m ∈ Finset.Icc a b, quadSpline (s - m) ≤ 1 := by
  by_cases hab : a ≤ b
  · rw [sum_quadSpline_eq_prim hab s]
    have h1 := hatPrim_le_half (s - a)
    have h2 := neg_half_le_hatPrim (s - b - 1)
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    norm_num

/-- The integer translates of the B-spline sum to `1` on `[a + 1, b]`. -/
theorem sum_quadSpline_eq_one {a b : ℤ} {s : ℝ} (h1 : (a : ℝ) + 1 ≤ s) (h2 : s ≤ (b : ℝ)) :
    ∑ m ∈ Finset.Icc a b, quadSpline (s - m) = 1 := by
  have hab : a ≤ b := by
    have h3 : (a : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h3
  rw [sum_quadSpline_eq_prim hab s]
  have e1 := hatPrim_of_ge (x := s - a) (by linarith)
  have e2 := hatPrim_of_le (x := s - b - 1) (by linarith)
  rw [e1, e2]
  norm_num

end BLT

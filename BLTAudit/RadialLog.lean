module

public import BLTAudit.TorusBalls

@[expose] public section

/-!
# M5. The radial clamped logarithm on the flat torus (§4.3, duality form of [HLζ])

For `0 < a ≤ b` and a centre `c ∈ ℂ`, the radial clamped logarithm on the flat torus of side `d` is
`radLog d a b c z = clampLog a b (torusDist d z c)`, where `clampLog a b ρ = log (b / clamp ρ a b)`
is `log (b / a)` for `ρ ≤ a`, `log (b / ρ)` on `[a, b]` and `0` for `ρ ≥ b`. Its partial derivatives
are `radLogGrad d a b c j` (`j = 0`: `∂/∂x`, `j = 1`: `∂/∂y`), set to `0` off the open annulus
`a < torusDist d z c < b`. This file proves:

* `continuous_radLog`, `radLog_add_latticePt`, `radLogGrad_add_latticePt`: continuity and
  `latticePt`-periodicity;
* `radLog_of_le`, `radLog_of_ge`, `radLog_nonneg`, `radLog_le`: the values on the three ranges and
  `0 ≤ radLog ≤ log (b / a)`;
* `measurable_radLogGrad`, `abs_radLogGrad_le`: measurability and `|radLogGrad| ≤ 1 / a`;
* `radLog_add_unitDir_sub`: the fundamental theorem of calculus along a unit segment in a
  coordinate direction (for `4 b ≤ d`), via `MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`:
  the segment meets the two circles of radii `a`, `b` around the translates of `c` in a countable
  set, and elsewhere the function is differentiable with derivative `radLogGrad`;
* `integral_radLogGrad_sq`: `∫_{periodBox d} |∇ radLog|² = 2π log (b / a)`;
* `integral_radLog_le`: `∫_{periodBox d} radLog ≤ π b² log (b / a)`.

The period integrals are reduced to planar integrals: a `latticePt`-periodic function has the same
integral over every translate of the period box (Fubini on `ℝ × ℝ` and the one-dimensional
`Function.Periodic.intervalIntegral_add_eq`); on the box centred at `c` the torus distance to `c`
is the planar distance wherever it is `< b ≤ d / 4`; then polar coordinates
(`Complex.integral_comp_polarCoord_symm`).

Not proved here: the ball growth (M4), the test function built from these logarithms and its
plaquette averages (M6, M7), the discrete duality (M8) or (L17); nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-! ### Definitions (interface) -/

/-- `log (b / clamp ρ a b)`: `log (b/a)` for `ρ ≤ a`, `log (b/ρ)` on `[a, b]`, `0` for `ρ ≥ b`. -/
def clampLog (a b ρ : ℝ) : ℝ := Real.log (b / max a (min ρ b))

/-- The radial clamped logarithm around `c` on the torus. -/
def radLog (d a b : ℝ) (c z : ℂ) : ℝ := clampLog a b (torusDist d z c)

/-- Its partial derivatives (`j = 0`: `∂/∂x`, `j = 1`: `∂/∂y`), zero off the open annulus `a < |z − c| < b`. -/
def radLogGrad (d a b : ℝ) (c : ℂ) (j : Fin 2) (z : ℂ) : ℝ :=
  if a < torusDist d z c ∧ torusDist d z c < b then
    -(![sper d (z.re - c.re), sper d (z.im - c.im)] j) / torusDist d z c ^ 2
  else 0

/-- Unit directions. -/
def unitDir (j : Fin 2) : ℂ := ![1, Complex.I] j

/-- The radial profile of `|∇ radLog|²`: `ρ⁻²` on the open annulus `a < ρ < b`, `0` elsewhere. -/
def radLogSqProfile (a b ρ : ℝ) : ℝ := if a < ρ ∧ ρ < b then (ρ ^ 2)⁻¹ else 0

/-! ### Small facts: `Fin 2`, unit directions, lattice points -/

theorem radLog_fin_two (j : Fin 2) : j = 0 ∨ j = 1 := by
  first
    | (revert j; decide)
    | (fin_cases j <;> decide)
    | (fin_cases j <;> simp)

theorem radLog_vec_zero (x y : ℝ) : (![x, y] : Fin 2 → ℝ) 0 = x := rfl

theorem radLog_vec_one (x y : ℝ) : (![x, y] : Fin 2 → ℝ) 1 = y := rfl

theorem radLog_unitDir_zero : unitDir 0 = 1 := rfl

theorem radLog_unitDir_one : unitDir 1 = Complex.I := rfl

theorem radLog_latticePt_re (d : ℝ) (m₁ m₂ : ℤ) : (latticePt d m₁ m₂).re = d * m₁ := rfl

theorem radLog_latticePt_im (d : ℝ) (m₁ m₂ : ℤ) : (latticePt d m₁ m₂).im = d * m₂ := rfl

theorem radLog_latticePt_zero (d : ℝ) : latticePt d 0 0 = 0 := by
  apply Complex.ext
  · first
      | (rw [radLog_latticePt_re, Int.cast_zero, mul_zero, Complex.zero_re]; done)
      | simp [latticePt]
  · first
      | (rw [radLog_latticePt_im, Int.cast_zero, mul_zero, Complex.zero_im]; done)
      | simp [latticePt]

/-- A coordinate vector against a unit direction. -/
theorem radLog_vec_eq (j : Fin 2) (x y : ℝ) :
    (![x, y] : Fin 2 → ℝ) j = x * (unitDir j).re + y * (unitDir j).im := by
  rcases radLog_fin_two j with rfl | rfl
  · rw [radLog_vec_zero, radLog_unitDir_zero, Complex.one_re, Complex.one_im]
    ring
  · rw [radLog_vec_one, radLog_unitDir_one, Complex.I_re, Complex.I_im]
    ring

/-- The unit directions have norm one. -/
theorem radLog_unitDir_normSq (j : Fin 2) :
    (unitDir j).re * (unitDir j).re + (unitDir j).im * (unitDir j).im = 1 := by
  rcases radLog_fin_two j with rfl | rfl
  · rw [radLog_unitDir_zero, Complex.one_re, Complex.one_im]
    ring
  · rw [radLog_unitDir_one, Complex.I_re, Complex.I_im]
    ring

/-- `x + d = x + d · 1` in the first coordinate. -/
theorem radLog_mk_add_re (d x y : ℝ) : (⟨x + d, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) + latticePt d 1 0 := by
  apply Complex.ext
  · first
      | (rw [Complex.add_re, radLog_latticePt_re, Int.cast_one, mul_one]; done)
      | simp [latticePt]
  · first
      | (rw [Complex.add_im, radLog_latticePt_im, Int.cast_zero, mul_zero, add_zero]; done)
      | simp [latticePt]

/-- `y + d = y + d · 1` in the second coordinate. -/
theorem radLog_mk_add_im (d x y : ℝ) : (⟨x, y + d⟩ : ℂ) = (⟨x, y⟩ : ℂ) + latticePt d 0 1 := by
  apply Complex.ext
  · first
      | (rw [Complex.add_re, radLog_latticePt_re, Int.cast_zero, mul_zero, add_zero]; done)
      | simp [latticePt]
  · first
      | (rw [Complex.add_im, radLog_latticePt_im, Int.cast_one, mul_one]; done)
      | simp [latticePt]

/-! ### The clamped logarithm -/

theorem radLog_clampLog_of_le {a b ρ : ℝ} (hab : a ≤ b) (h : ρ ≤ a) :
    clampLog a b ρ = Real.log (b / a) := by
  have hm : max a (min ρ b) = a := max_eq_left (le_trans (min_le_left ρ b) h)
  unfold clampLog
  rw [hm]

theorem radLog_clampLog_of_ge {a b ρ : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : b ≤ ρ) :
    clampLog a b ρ = 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hm : max a (min ρ b) = b := by
    rw [min_eq_right h, max_eq_right hab]
  unfold clampLog
  rw [hm, div_self hb.ne', Real.log_one]

theorem radLog_clampLog_of_mem {a b ρ : ℝ} (h1 : a ≤ ρ) (h2 : ρ ≤ b) :
    clampLog a b ρ = Real.log (b / ρ) := by
  have hm : max a (min ρ b) = ρ := by
    rw [min_eq_left h2, max_eq_right h1]
  unfold clampLog
  rw [hm]

theorem radLog_clampLog_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ρ : ℝ) :
    0 ≤ clampLog a b ρ := by
  have hm0 : 0 < max a (min ρ b) := lt_of_lt_of_le ha (le_max_left _ _)
  have hmb : max a (min ρ b) ≤ b := max_le hab (min_le_right _ _)
  unfold clampLog
  exact Real.log_nonneg ((one_le_div hm0).mpr hmb)

theorem radLog_clampLog_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ρ : ℝ) :
    clampLog a b ρ ≤ Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hm0 : 0 < max a (min ρ b) := lt_of_lt_of_le ha (le_max_left _ _)
  unfold clampLog
  exact Real.log_le_log (div_pos hb hm0)
    (div_le_div_of_nonneg_left hb.le ha (le_max_left _ _))

/-- On the open annulus, `clampLog a b ‖w‖ = log b − log (w.re² + w.im²) / 2`. -/
theorem radLog_clampLog_eq_log_normSq {a b : ℝ} (ha : 0 < a) {w : ℂ} (h1 : a < ‖w‖)
    (h2 : ‖w‖ < b) :
    clampLog a b ‖w‖ = Real.log b - Real.log (w.re * w.re + w.im * w.im) / 2 := by
  have hw : 0 < ‖w‖ := lt_trans ha h1
  have hb : 0 < b := lt_trans hw h2
  have hc : clampLog a b ‖w‖ = Real.log (b / ‖w‖) := radLog_clampLog_of_mem h1.le h2.le
  have hQ : w.re * w.re + w.im * w.im = ‖w‖ * ‖w‖ := by
    rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  rw [hc, hQ, Real.log_div hb.ne' hw.ne', Real.log_mul hw.ne' hw.ne']
  ring

theorem radLog_continuous_clampLog {a : ℝ} (ha : 0 < a) (b : ℝ) : Continuous (clampLog a b) := by
  have hm : Continuous (fun ρ : ℝ => max a (min ρ b)) := by
    first
      | exact continuous_const.max (continuous_id'.min continuous_const)
      | fun_prop
  have hpos : ∀ ρ : ℝ, 0 < max a (min ρ b) := fun ρ => lt_of_lt_of_le ha (le_max_left _ _)
  by_cases hb : b = 0
  · have he : clampLog a b = fun _ => Real.log 0 := by
      funext ρ
      show Real.log (b / max a (min ρ b)) = Real.log 0
      rw [hb, zero_div]
    rw [he]
    exact continuous_const
  · have hdiv : Continuous (fun ρ : ℝ => b / max a (min ρ b)) := by
      first
        | exact continuous_const.div₀ hm (fun ρ => (hpos ρ).ne')
        | exact continuous_const.div hm (fun ρ => (hpos ρ).ne')
        | exact Continuous.div continuous_const hm (fun ρ => (hpos ρ).ne')
    show Continuous (fun ρ : ℝ => Real.log (b / max a (min ρ b)))
    exact hdiv.log (fun ρ => div_ne_zero hb (hpos ρ).ne')

/-! ### Continuity and measurability -/

theorem radLog_continuous_line (z u : ℂ) : Continuous (fun s : ℝ => z + (s : ℂ) * u) := by
  first
    | exact continuous_const.fun_add (Complex.continuous_ofReal.fun_mul continuous_const)
    | exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    | fun_prop

theorem radLog_continuous_re_sub (c : ℂ) : Continuous (fun z : ℂ => z.re - c.re) := by
  first
    | exact Complex.continuous_re.fun_sub continuous_const
    | exact Complex.continuous_re.sub continuous_const
    | fun_prop

theorem radLog_continuous_im_sub (c : ℂ) : Continuous (fun z : ℂ => z.im - c.im) := by
  first
    | exact Complex.continuous_im.fun_sub continuous_const
    | exact Complex.continuous_im.sub continuous_const
    | fun_prop

/-- The torus distance to a fixed point is `1`-Lipschitz, hence continuous. -/
theorem radLog_continuous_torusDist {d : ℝ} (hd : 0 < d) (c : ℂ) :
    Continuous (fun z : ℂ => torusDist d z c) := by
  have hL : LipschitzWith 1 (fun z : ℂ => torusDist d z c) := by
    refine LipschitzWith.of_le_add (fun x y => ?_)
    show torusDist d x c ≤ torusDist d y c + dist x y
    have h1 := torusDist_triangle hd x y c
    have h2 := torusDist_le_norm_sub hd x y
    rw [dist_eq_norm]
    linarith
  exact hL.continuous

theorem radLog_continuous_torusDist_line {d : ℝ} (hd : 0 < d) (c z u : ℂ) :
    Continuous (fun t : ℝ => torusDist d (z + (t : ℂ) * u) c) :=
  (radLog_continuous_torusDist hd c).comp (radLog_continuous_line z u)

/-- `radLog` is continuous (for `0 < a`). -/
theorem continuous_radLog {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (c : ℂ) : Continuous (radLog d a b c) := by
  show Continuous (fun z : ℂ => clampLog a b (torusDist d z c))
  exact (radLog_continuous_clampLog ha b).comp (radLog_continuous_torusDist hd c)

theorem radLog_continuous_segment {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (c z u : ℂ) :
    Continuous (fun s : ℝ => radLog d a b c (z + (s : ℂ) * u)) :=
  (continuous_radLog hd ha c).comp (radLog_continuous_line z u)

theorem radLog_measurable_sper (d : ℝ) : Measurable (sper d) := by
  have hr : Measurable (fun x : ℝ => ((round (x / d) : ℤ) : ℝ)) := by
    have h1 : (fun x : ℝ => ((round (x / d) : ℤ) : ℝ)) =
        fun x : ℝ => ((⌊x / d + 1 / 2⌋ : ℤ) : ℝ) := by
      funext x
      rw [round_eq]
    rw [h1]
    have h2 : Measurable (fun x : ℝ => ⌊x / d + 1 / 2⌋) :=
      Measurable.floor ((measurable_id'.div_const d).add_const (1 / 2))
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp h2
  have h3 : Measurable (fun x : ℝ => x - d * ((round (x / d) : ℤ) : ℝ)) := by
    first
      | exact measurable_id'.fun_sub (measurable_const.fun_mul hr)
      | exact measurable_id'.sub (measurable_const.mul hr)
      | fun_prop
  exact h3

/-! ### Values, periodicity, bounds (interface) -/

/-- `radLog` is periodic under the lattice `dℤ + dℤ i`. -/
theorem radLog_add_latticePt {d : ℝ} (hd : 0 < d) (a b : ℝ) (c z : ℂ) (m₁ m₂ : ℤ) :
    radLog d a b c (z + latticePt d m₁ m₂) = radLog d a b c z := by
  unfold radLog
  rw [torusDist_add_latticePt_left hd]

/-- `radLogGrad` is periodic under the lattice `dℤ + dℤ i`. -/
theorem radLogGrad_add_latticePt {d : ℝ} (hd : 0 < d) (a b : ℝ) (c : ℂ) (j : Fin 2) (z : ℂ) (m₁ m₂ : ℤ) :
    radLogGrad d a b c j (z + latticePt d m₁ m₂) = radLogGrad d a b c j z := by
  have hre : (z + latticePt d m₁ m₂).re - c.re = (z.re - c.re) + d * m₁ := by
    rw [Complex.add_re, radLog_latticePt_re]
    ring
  have him : (z + latticePt d m₁ m₂).im - c.im = (z.im - c.im) + d * m₂ := by
    rw [Complex.add_im, radLog_latticePt_im]
    ring
  unfold radLogGrad
  rw [torusDist_add_latticePt_left hd, hre, him, sper_add_mul hd (z.re - c.re) m₁,
    sper_add_mul hd (z.im - c.im) m₂]

/-- `radLog = log (b / a)` on the inner disc. -/
theorem radLog_of_le {d a b : ℝ} {c z : ℂ} (hab : a ≤ b) (h : torusDist d z c ≤ a) :
    radLog d a b c z = Real.log (b / a) :=
  radLog_clampLog_of_le hab h

/-- `radLog = 0` outside the outer disc. -/
theorem radLog_of_ge {d a b : ℝ} {c z : ℂ} (ha : 0 < a) (hab : a ≤ b) (h : b ≤ torusDist d z c) :
    radLog d a b c z = 0 :=
  radLog_clampLog_of_ge ha hab h

/-- `0 ≤ radLog`. -/
theorem radLog_nonneg {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c z : ℂ) : 0 ≤ radLog d a b c z :=
  radLog_clampLog_nonneg ha hab (torusDist d z c)

/-- `radLog ≤ log (b / a)`. -/
theorem radLog_le {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c z : ℂ) : radLog d a b c z ≤ Real.log (b / a) :=
  radLog_clampLog_le ha hab (torusDist d z c)

/-- `radLogGrad` on the open annulus. -/
theorem radLogGrad_of_mem {d a b : ℝ} {c z : ℂ} (j : Fin 2)
    (h : a < torusDist d z c ∧ torusDist d z c < b) :
    radLogGrad d a b c j z =
      -((![sper d (z.re - c.re), sper d (z.im - c.im)] : Fin 2 → ℝ) j) / torusDist d z c ^ 2 := by
  first
    | exact ite_eq_left h
    | (unfold radLogGrad; exact ite_eq_left h)

/-- `radLogGrad` off the open annulus. -/
theorem radLogGrad_of_not_mem {d a b : ℝ} {c z : ℂ} (j : Fin 2)
    (h : ¬ (a < torusDist d z c ∧ torusDist d z c < b)) : radLogGrad d a b c j z = 0 := by
  first
    | exact ite_eq_right h
    | (unfold radLogGrad; exact ite_eq_right h)

/-- `radLogGrad` is measurable. -/
theorem measurable_radLogGrad {d : ℝ} (hd : 0 < d) (a b : ℝ) (c : ℂ) (j : Fin 2) :
    Measurable (radLogGrad d a b c j) := by
  have hT : Measurable (fun z : ℂ => torusDist d z c) :=
    (radLog_continuous_torusDist hd c).measurable
  have hre : Measurable (fun z : ℂ => sper d (z.re - c.re)) :=
    (radLog_measurable_sper d).comp (radLog_continuous_re_sub c).measurable
  have him : Measurable (fun z : ℂ => sper d (z.im - c.im)) :=
    (radLog_measurable_sper d).comp (radLog_continuous_im_sub c).measurable
  have hvec : Measurable
      (fun z : ℂ => (![sper d (z.re - c.re), sper d (z.im - c.im)] : Fin 2 → ℝ) j) := by
    rcases radLog_fin_two j with rfl | rfl
    · exact hre
    · exact him
  have hthen : Measurable (fun z : ℂ =>
      -((![sper d (z.re - c.re), sper d (z.im - c.im)] : Fin 2 → ℝ) j) / torusDist d z c ^ 2) := by
    first
      | exact hvec.fun_neg.fun_div (hT.pow_const 2)
      | exact hvec.neg.div (hT.pow_const 2)
      | fun_prop
  have hset : MeasurableSet {z : ℂ | a < torusDist d z c ∧ torusDist d z c < b} := by
    first
      | exact (measurableSet_lt measurable_const hT).inter (measurableSet_lt hT measurable_const)
      | exact hT measurableSet_Ioo
  show Measurable (fun z : ℂ => if a < torusDist d z c ∧ torusDist d z c < b then
    -((![sper d (z.re - c.re), sper d (z.im - c.im)] : Fin 2 → ℝ) j) / torusDist d z c ^ 2 else 0)
  exact Measurable.ite hset hthen measurable_const

/-- Each coordinate of the periodic difference is at most the torus distance. -/
theorem radLog_abs_vec_le (d : ℝ) (c z : ℂ) (j : Fin 2) :
    |(![sper d (z.re - c.re), sper d (z.im - c.im)] : Fin 2 → ℝ) j| ≤ torusDist d z c := by
  rcases radLog_fin_two j with rfl | rfl
  · show |sper d (z.re - c.re)| ≤ Real.sqrt (sper d (z.re - c.re) ^ 2 + sper d (z.im - c.im) ^ 2)
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · show |sper d (z.im - c.im)| ≤ Real.sqrt (sper d (z.re - c.re) ^ 2 + sper d (z.im - c.im) ^ 2)
    exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem radLog_abs_div_sq_le {v T a : ℝ} (ha : 0 < a) (hT : a < T) (hv : |v| ≤ T) :
    |-v / T ^ 2| ≤ 1 / a := by
  have hT0 : 0 < T := lt_trans ha hT
  have hT2 : 0 < T ^ 2 := pow_pos hT0 2
  calc |-v / T ^ 2| = |v| / T ^ 2 := by rw [abs_div, abs_neg, abs_of_pos hT2]
    _ ≤ T / T ^ 2 := div_le_div_of_nonneg_right hv hT2.le
    _ = 1 / T := by rw [pow_two, ← div_div, div_self hT0.ne']
    _ ≤ 1 / a := one_div_le_one_div_of_le ha hT.le

/-- `|radLogGrad| ≤ 1 / a`. -/
theorem abs_radLogGrad_le {d a b : ℝ} (ha : 0 < a) (c : ℂ) (j : Fin 2) (z : ℂ) : |radLogGrad d a b c j z| ≤ 1 / a := by
  by_cases h : a < torusDist d z c ∧ torusDist d z c < b
  · rw [radLogGrad_of_mem j h]
    exact radLog_abs_div_sq_le ha h.1 (radLog_abs_vec_le d c z j)
  · rw [radLogGrad_of_not_mem j h, abs_zero]
    exact le_of_lt (one_div_pos.mpr ha)

/-! ### The fundamental theorem of calculus along a coordinate segment -/

/-- The circle of radius `r` around `−p` meets the line `s ↦ s u` (`|u| = 1`) in at most two
points. -/
theorem radLog_countable_level (p u : ℂ) (hu : u.re * u.re + u.im * u.im = 1) (r : ℝ) :
    Set.Countable {s : ℝ | ‖p + (s : ℂ) * u‖ = r} := by
  have hsub : {s : ℝ | ‖p + (s : ℂ) * u‖ = r} ⊆
      {Real.sqrt (r * r - (p.re * p.re + p.im * p.im) +
          (p.re * u.re + p.im * u.im) * (p.re * u.re + p.im * u.im)) - (p.re * u.re + p.im * u.im),
        -Real.sqrt (r * r - (p.re * p.re + p.im * p.im) +
          (p.re * u.re + p.im * u.im) * (p.re * u.re + p.im * u.im)) - (p.re * u.re + p.im * u.im)} := by
    intro s hs
    have hs' : ‖p + (s : ℂ) * u‖ = r := hs
    have h0 : (p + (s : ℂ) * u).re * (p + (s : ℂ) * u).re +
        (p + (s : ℂ) * u).im * (p + (s : ℂ) * u).im = r * r := by
      rw [← Complex.normSq_apply, ← Complex.norm_mul_self_eq_normSq, hs']
    have hQ : (p.re + s * u.re) * (p.re + s * u.re) + (p.im + s * u.im) * (p.im + s * u.im) =
        r * r := by
      rw [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h0
      exact h0
    have hsq : (s + (p.re * u.re + p.im * u.im)) * (s + (p.re * u.re + p.im * u.im)) =
        r * r - (p.re * p.re + p.im * p.im) +
          (p.re * u.re + p.im * u.im) * (p.re * u.re + p.im * u.im) := by
      linear_combination hQ - (s * s) * hu
    have hD : 0 ≤ r * r - (p.re * p.re + p.im * p.im) +
        (p.re * u.re + p.im * u.im) * (p.re * u.re + p.im * u.im) := by
      rw [← hsq]
      exact mul_self_nonneg _
    have hroot := Real.mul_self_sqrt hD
    rw [← hroot] at hsq
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases mul_self_eq_mul_self_iff.mp hsq with h | h
    · left
      linarith
    · right
      linarith
  exact Set.Countable.mono hsub ((Set.countable_singleton _).insert _)

/-- The parameters where the torus distance to `c` equals `a` or `b` form a countable set. -/
theorem radLog_countable_exceptional (d a b : ℝ) (c z : ℂ) (j : Fin 2) :
    Set.Countable {s : ℝ | torusDist d (z + (s : ℂ) * unitDir j) c = a ∨
      torusDist d (z + (s : ℂ) * unitDir j) c = b} := by
  have hu := radLog_unitDir_normSq j
  have hU : Set.Countable (⋃ m : ℤ × ℤ,
      ({s : ℝ | ‖(z - c - latticePt d m.1 m.2) + (s : ℂ) * unitDir j‖ = a} ∪
        {s : ℝ | ‖(z - c - latticePt d m.1 m.2) + (s : ℂ) * unitDir j‖ = b})) :=
    Set.countable_iUnion (fun m =>
      (radLog_countable_level _ _ hu a).union (radLog_countable_level _ _ hu b))
  refine Set.Countable.mono ?_ hU
  intro s hs
  have hs' : torusDist d (z + (s : ℂ) * unitDir j) c = a ∨
      torusDist d (z + (s : ℂ) * unitDir j) c = b := hs
  obtain ⟨m₁, m₂, hm⟩ := nearLift_eq_add_latticePt d (z + (s : ℂ) * unitDir j) c
  have hn := norm_sub_nearLift d (z + (s : ℂ) * unitDir j) c
  rw [hm] at hn
  have hq : z + (s : ℂ) * unitDir j - (c + latticePt d m₁ m₂) =
      (z - c - latticePt d m₁ m₂) + (s : ℂ) * unitDir j := by ring
  rw [hq] at hn
  rw [Set.mem_iUnion]
  refine ⟨(m₁, m₂), ?_⟩
  rcases hs' with h | h
  · first
      | exact Or.inl (hn.trans h)
      | (rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq]; exact Or.inl (hn.trans h))
  · first
      | exact Or.inr (hn.trans h)
      | (rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq]; exact Or.inr (hn.trans h))

/-- The derivative of `t ↦ ‖p + t u‖²` (written with real and imaginary parts). -/
theorem radLog_hasDerivAt_normSq (p u : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (p + (t : ℂ) * u).re * (p + (t : ℂ) * u).re +
        (p + (t : ℂ) * u).im * (p + (t : ℂ) * u).im)
      (2 * ((p + (s : ℂ) * u).re * u.re + (p + (s : ℂ) * u).im * u.im)) s := by
  have hre : ∀ t : ℝ, (p + (t : ℂ) * u).re = p.re + t * u.re := fun t => by
    rw [Complex.add_re, Complex.re_ofReal_mul]
  have him : ∀ t : ℝ, (p + (t : ℂ) * u).im = p.im + t * u.im := fun t => by
    rw [Complex.add_im, Complex.im_ofReal_mul]
  have h1 : HasDerivAt (fun t : ℝ => p.re + t * u.re) u.re s := by
    first
      | exact (((hasDerivAt_id' s).mul_const u.re).const_add p.re).congr_deriv (one_mul u.re)
      | exact (hasDerivAt_mul_const u.re).const_add p.re
      | exact ((hasDerivAt_const s p.re).fun_add ((hasDerivAt_id' s).mul_const u.re)).congr_deriv
          (by ring)
  have h2 : HasDerivAt (fun t : ℝ => p.im + t * u.im) u.im s := by
    first
      | exact (((hasDerivAt_id' s).mul_const u.im).const_add p.im).congr_deriv (one_mul u.im)
      | exact (hasDerivAt_mul_const u.im).const_add p.im
      | exact ((hasDerivAt_const s p.im).fun_add ((hasDerivAt_id' s).mul_const u.im)).congr_deriv
          (by ring)
  have h3 : HasDerivAt (fun t : ℝ => (p.re + t * u.re) * (p.re + t * u.re) +
      (p.im + t * u.im) * (p.im + t * u.im))
      (2 * ((p.re + s * u.re) * u.re + (p.im + s * u.im) * u.im)) s := by
    have h := (h1.fun_mul h1).fun_add (h2.fun_mul h2)
    exact h.congr_deriv (by ring)
  have hpt : ∀ t : ℝ, (p + (t : ℂ) * u).re * (p + (t : ℂ) * u).re +
      (p + (t : ℂ) * u).im * (p + (t : ℂ) * u).im =
      (p.re + t * u.re) * (p.re + t * u.re) + (p.im + t * u.im) * (p.im + t * u.im) := by
    intro t
    rw [hre t, him t]
  have hev : (fun t : ℝ => (p + (t : ℂ) * u).re * (p + (t : ℂ) * u).re +
      (p + (t : ℂ) * u).im * (p + (t : ℂ) * u).im) =ᶠ[nhds s]
      (fun t : ℝ => (p.re + t * u.re) * (p.re + t * u.re) +
        (p.im + t * u.im) * (p.im + t * u.im)) :=
    Filter.Eventually.of_forall hpt
  rw [hre s, him s]
  exact h3.congr_of_eventuallyEq hev

/-- The derivative of `t ↦ log b − log ‖p + t u‖² / 2`. -/
theorem radLog_hasDerivAt_logNormSq (p u : ℂ) (b s : ℝ) (hs : p + (s : ℂ) * u ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log b - Real.log ((p + (t : ℂ) * u).re * (p + (t : ℂ) * u).re +
        (p + (t : ℂ) * u).im * (p + (t : ℂ) * u).im) / 2)
      (-(((p + (s : ℂ) * u).re * u.re + (p + (s : ℂ) * u).im * u.im) /
        ‖p + (s : ℂ) * u‖ ^ 2)) s := by
  have hQ : (p + (s : ℂ) * u).re * (p + (s : ℂ) * u).re +
      (p + (s : ℂ) * u).im * (p + (s : ℂ) * u).im = ‖p + (s : ℂ) * u‖ ^ 2 := by
    rw [pow_two, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  have hpos : 0 < ‖p + (s : ℂ) * u‖ := norm_pos_iff.mpr hs
  have hQne : (p + (s : ℂ) * u).re * (p + (s : ℂ) * u).re +
      (p + (s : ℂ) * u).im * (p + (s : ℂ) * u).im ≠ 0 := by
    rw [hQ]
    exact pow_ne_zero 2 hpos.ne'
  have h := (((radLog_hasDerivAt_normSq p u s).log hQne).div_const 2).const_sub (Real.log b)
  refine h.congr_deriv ?_
  rw [hQ]
  first
    | ring
    | (field_simp; ring)

/-- Inside the inner disc the function is locally constant. -/
theorem radLog_hasDerivAt_inner {d : ℝ} (hd : 0 < d) {a b : ℝ} (hab : a ≤ b) (c z : ℂ) (j : Fin 2)
    (s : ℝ) (h : torusDist d (z + (s : ℂ) * unitDir j) c < a) :
    HasDerivAt (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j))
      (radLogGrad d a b c j (z + (s : ℂ) * unitDir j)) s := by
  have hng : ¬ (a < torusDist d (z + (s : ℂ) * unitDir j) c ∧
      torusDist d (z + (s : ℂ) * unitDir j) c < b) :=
    fun h' => absurd h'.1 (not_lt.mpr h.le)
  rw [radLogGrad_of_not_mem j hng]
  have hcont := radLog_continuous_torusDist_line hd c z (unitDir j)
  have hev : ∀ᶠ (t : ℝ) in nhds s, torusDist d (z + (t : ℂ) * unitDir j) c ∈ Set.Iio a :=
    hcont.continuousAt.eventually_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr h))
  have hpt : ∀ t : ℝ, torusDist d (z + (t : ℂ) * unitDir j) c ∈ Set.Iio a →
      radLog d a b c (z + (t : ℂ) * unitDir j) = Real.log (b / a) :=
    fun t ht => radLog_of_le hab (Set.mem_Iio.mp ht).le
  have hev' : (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j)) =ᶠ[nhds s]
      (fun _ : ℝ => Real.log (b / a)) := hev.mono hpt
  exact (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => Real.log (b / a)) 0 s).congr_of_eventuallyEq
    hev'

/-- Outside the outer disc the function is locally zero. -/
theorem radLog_hasDerivAt_outer {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (c z : ℂ) (j : Fin 2) (s : ℝ) (h : b < torusDist d (z + (s : ℂ) * unitDir j) c) :
    HasDerivAt (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j))
      (radLogGrad d a b c j (z + (s : ℂ) * unitDir j)) s := by
  have hng : ¬ (a < torusDist d (z + (s : ℂ) * unitDir j) c ∧
      torusDist d (z + (s : ℂ) * unitDir j) c < b) :=
    fun h' => absurd h'.2 (not_lt.mpr h.le)
  rw [radLogGrad_of_not_mem j hng]
  have hcont := radLog_continuous_torusDist_line hd c z (unitDir j)
  have hev : ∀ᶠ (t : ℝ) in nhds s, torusDist d (z + (t : ℂ) * unitDir j) c ∈ Set.Ioi b :=
    hcont.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr h))
  have hpt : ∀ t : ℝ, torusDist d (z + (t : ℂ) * unitDir j) c ∈ Set.Ioi b →
      radLog d a b c (z + (t : ℂ) * unitDir j) = 0 :=
    fun t ht => radLog_of_ge ha hab (Set.mem_Ioi.mp ht).le
  have hev' : (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j)) =ᶠ[nhds s]
      (fun _ : ℝ => (0 : ℝ)) := hev.mono hpt
  exact (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s).congr_of_eventuallyEq hev'

/-- On the open annulus, near a parameter where the nearest translate of `c` is `c + λ`. -/
theorem radLog_hasDerivAt_annulus_aux {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a)
    (hb : 4 * b ≤ d) (c z p : ℂ) (j : Fin 2) (m₁ m₂ : ℤ) (hp : p = z - c - latticePt d m₁ m₂)
    (s : ℝ) (h1 : a < ‖p + (s : ℂ) * unitDir j‖) (h2 : ‖p + (s : ℂ) * unitDir j‖ < b) :
    HasDerivAt (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j))
      (-(((p + (s : ℂ) * unitDir j).re * (unitDir j).re +
          (p + (s : ℂ) * unitDir j).im * (unitDir j).im) / ‖p + (s : ℂ) * unitDir j‖ ^ 2)) s := by
  have hφ : Continuous (fun t : ℝ => ‖p + (t : ℂ) * unitDir j‖) :=
    continuous_norm.comp (radLog_continuous_line p (unitDir j))
  have hev : ∀ᶠ (t : ℝ) in nhds s, ‖p + (t : ℂ) * unitDir j‖ ∈ Set.Ioo a b :=
    hφ.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ⟨h1, h2⟩))
  have hpt : ∀ t : ℝ, ‖p + (t : ℂ) * unitDir j‖ ∈ Set.Ioo a b →
      radLog d a b c (z + (t : ℂ) * unitDir j) =
        Real.log b - Real.log ((p + (t : ℂ) * unitDir j).re * (p + (t : ℂ) * unitDir j).re +
          (p + (t : ℂ) * unitDir j).im * (p + (t : ℂ) * unitDir j).im) / 2 := by
    intro t ht
    have ht1 : a < ‖p + (t : ℂ) * unitDir j‖ := (Set.mem_Ioo.mp ht).1
    have ht2 : ‖p + (t : ℂ) * unitDir j‖ < b := (Set.mem_Ioo.mp ht).2
    have heq : z + (t : ℂ) * unitDir j - c - latticePt d m₁ m₂ = p + (t : ℂ) * unitDir j := by
      rw [hp]
      ring
    have hlt : ‖z + (t : ℂ) * unitDir j - c - latticePt d m₁ m₂‖ < d / 2 := by
      rw [heq]
      linarith
    have hT : torusDist d (z + (t : ℂ) * unitDir j) c = ‖p + (t : ℂ) * unitDir j‖ := by
      rw [torusDist_eq_norm_of_lt hd hlt, heq]
    show clampLog a b (torusDist d (z + (t : ℂ) * unitDir j) c) = _
    rw [hT]
    exact radLog_clampLog_eq_log_normSq ha ht1 ht2
  have hev' : (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j)) =ᶠ[nhds s]
      (fun t : ℝ => Real.log b - Real.log ((p + (t : ℂ) * unitDir j).re *
          (p + (t : ℂ) * unitDir j).re +
        (p + (t : ℂ) * unitDir j).im * (p + (t : ℂ) * unitDir j).im) / 2) := hev.mono hpt
  have hne : p + (s : ℂ) * unitDir j ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    linarith
  exact (radLog_hasDerivAt_logNormSq p (unitDir j) b s hne).congr_of_eventuallyEq hev'

/-- The real part of the periodic difference, near the translate `c + λ`. -/
theorem radLog_sper_re_eq {d : ℝ} (hd : 0 < d) {w c q : ℂ} {m₁ m₂ : ℤ}
    (hq : q = w - c - latticePt d m₁ m₂) (h : ‖q‖ < d / 2) : sper d (w.re - c.re) = q.re := by
  have hre : q.re = w.re - c.re - d * m₁ := by
    rw [hq, Complex.sub_re, Complex.sub_re, radLog_latticePt_re]
  have habs : |w.re - c.re - d * m₁| < d / 2 := by
    rw [← hre]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm q) h
  rw [sper_eq_of_abs_lt hd habs, hre]

/-- The imaginary part of the periodic difference, near the translate `c + λ`. -/
theorem radLog_sper_im_eq {d : ℝ} (hd : 0 < d) {w c q : ℂ} {m₁ m₂ : ℤ}
    (hq : q = w - c - latticePt d m₁ m₂) (h : ‖q‖ < d / 2) : sper d (w.im - c.im) = q.im := by
  have him : q.im = w.im - c.im - d * m₂ := by
    rw [hq, Complex.sub_im, Complex.sub_im, radLog_latticePt_im]
  have habs : |w.im - c.im - d * m₂| < d / 2 := by
    rw [← him]
    exact lt_of_le_of_lt (Complex.abs_im_le_norm q) h
  rw [sper_eq_of_abs_lt hd habs, him]

/-- On the open annulus the derivative along the segment is `radLogGrad`. -/
theorem radLog_hasDerivAt_annulus {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hb : 4 * b ≤ d)
    (c z : ℂ) (j : Fin 2) (s : ℝ) (h1 : a < torusDist d (z + (s : ℂ) * unitDir j) c)
    (h2 : torusDist d (z + (s : ℂ) * unitDir j) c < b) :
    HasDerivAt (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j))
      (radLogGrad d a b c j (z + (s : ℂ) * unitDir j)) s := by
  obtain ⟨m₁, m₂, hm⟩ := nearLift_eq_add_latticePt d (z + (s : ℂ) * unitDir j) c
  have hn := norm_sub_nearLift d (z + (s : ℂ) * unitDir j) c
  rw [hm] at hn
  have hq' : z + (s : ℂ) * unitDir j - (c + latticePt d m₁ m₂) =
      z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j := by ring
  rw [hq'] at hn
  have h1' : a < ‖z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j‖ := by
    rw [hn]
    exact h1
  have h2' : ‖z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j‖ < b := by
    rw [hn]
    exact h2
  have hD := radLog_hasDerivAt_annulus_aux hd ha hb c z (z - c - latticePt d m₁ m₂) j m₁ m₂ rfl s
    h1' h2'
  have hlt : ‖z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j‖ < d / 2 := by linarith
  have hq : z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j =
      z + (s : ℂ) * unitDir j - c - latticePt d m₁ m₂ := by ring
  have hre := radLog_sper_re_eq hd hq hlt
  have him := radLog_sper_im_eq hd hq hlt
  have hgrad : radLogGrad d a b c j (z + (s : ℂ) * unitDir j) =
      -(((z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j).re * (unitDir j).re +
          (z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j).im * (unitDir j).im) /
        ‖z - c - latticePt d m₁ m₂ + (s : ℂ) * unitDir j‖ ^ 2) := by
    rw [radLogGrad_of_mem j (And.intro h1 h2), hre, him, radLog_vec_eq, ← hn, neg_div]
  rw [hgrad]
  exact hD

/-- Off the two circles the function is differentiable along the segment, with derivative
`radLogGrad`. -/
theorem radLog_hasDerivAt_segment {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : 4 * b ≤ d) (c z : ℂ) (j : Fin 2) (s : ℝ)
    (hsa : torusDist d (z + (s : ℂ) * unitDir j) c ≠ a)
    (hsb : torusDist d (z + (s : ℂ) * unitDir j) c ≠ b) :
    HasDerivAt (fun t : ℝ => radLog d a b c (z + (t : ℂ) * unitDir j))
      (radLogGrad d a b c j (z + (s : ℂ) * unitDir j)) s := by
  rcases lt_or_gt_of_ne hsa with h1 | h1
  · exact radLog_hasDerivAt_inner hd hab c z j s h1
  · rcases lt_or_gt_of_ne hsb with h2 | h2
    · exact radLog_hasDerivAt_annulus hd ha hb c z j s h1 h2
    · exact radLog_hasDerivAt_outer hd ha hab c z j s h2

theorem radLog_intervalIntegrable_grad {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (c z : ℂ)
    (j : Fin 2) :
    IntervalIntegrable (fun s : ℝ => radLogGrad d a b c j (z + (s : ℂ) * unitDir j))
      MeasureTheory.volume 0 1 := by
  have hm : Measurable (fun s : ℝ => radLogGrad d a b c j (z + (s : ℂ) * unitDir j)) :=
    (measurable_radLogGrad hd a b c j).comp (radLog_continuous_line z (unitDir j)).measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    hm.aestronglyMeasurable (1 / a)
    (Filter.Eventually.of_forall (fun s => by
      rw [Real.norm_eq_abs]
      exact abs_radLogGrad_le ha c j _))

/-- FTC along a unit segment in a coordinate direction. -/
theorem radLog_add_unitDir_sub {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : 4 * b ≤ d)
    (c z : ℂ) (j : Fin 2) :
    radLog d a b c (z + unitDir j) - radLog d a b c z =
      ∫ s in (0 : ℝ)..1, radLogGrad d a b c j (z + (s : ℂ) * unitDir j) := by
  have hcount := radLog_countable_exceptional d a b c z j
  have hcont : ContinuousOn (fun s : ℝ => radLog d a b c (z + (s : ℂ) * unitDir j))
      (Set.Icc 0 1) :=
    (radLog_continuous_segment hd ha c z (unitDir j)).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ {s : ℝ | torusDist d (z + (s : ℂ) * unitDir j) c = a ∨
      torusDist d (z + (s : ℂ) * unitDir j) c = b},
      HasDerivAt (fun s : ℝ => radLog d a b c (z + (s : ℂ) * unitDir j))
        (radLogGrad d a b c j (z + (s : ℂ) * unitDir j)) s := by
    intro s hs
    have hs' : ¬ (torusDist d (z + (s : ℂ) * unitDir j) c = a ∨
        torusDist d (z + (s : ℂ) * unitDir j) c = b) := hs.2
    exact radLog_hasDerivAt_segment hd ha hab hb c z j s (fun h => hs' (Or.inl h))
      (fun h => hs' (Or.inr h))
  have hint := radLog_intervalIntegrable_grad hd (b := b) ha c z j
  have key := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun s : ℝ => radLog d a b c (z + (s : ℂ) * unitDir j))
    (fun s : ℝ => radLogGrad d a b c j (z + (s : ℂ) * unitDir j)) zero_le_one hcount hcont hderiv
    hint
  have e1 : z + ((1 : ℝ) : ℂ) * unitDir j = z + unitDir j := by
    rw [Complex.ofReal_one, one_mul]
  have e0 : z + ((0 : ℝ) : ℂ) * unitDir j = z := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
  calc radLog d a b c (z + unitDir j) - radLog d a b c z
      = radLog d a b c (z + ((1 : ℝ) : ℂ) * unitDir j) -
          radLog d a b c (z + ((0 : ℝ) : ℂ) * unitDir j) := by rw [e1, e0]
    _ = ∫ s in (0 : ℝ)..1, radLogGrad d a b c j (z + (s : ℂ) * unitDir j) := key.symm

/-! ### Integrals over boxes of periodic functions -/

theorem radLog_measurableSet_reProdIm {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ×ℂ t) :=
  (Complex.continuous_re.measurable hs).inter (Complex.continuous_im.measurable ht)

/-- An integral over `s ×ℂ t` as an integral over `s ×ˢ t ⊆ ℝ × ℝ`. -/
theorem radLog_setIntegral_reProdIm (F : ℂ → ℝ) (s t : Set ℝ) :
    ∫ z in s ×ℂ t, F z = ∫ p in s ×ˢ t, F ⟨p.1, p.2⟩ := by
  have h := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) (s ×ˢ t)
  first
    | exact h
    | (have hpre : Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) = s ×ℂ t := by
         ext z
         simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod,
           Complex.mem_reProdIm]
       rw [hpre] at h
       simpa only [Complex.measurableEquivRealProd_apply] using h)

/-- Fubini on a product box. -/
theorem radLog_setIntegral_reProdIm_iter (F : ℂ → ℝ) (s t : Set ℝ)
    (hF : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) (s ×ˢ t)) :
    ∫ z in s ×ℂ t, F z = ∫ x in s, ∫ y in t, F ⟨x, y⟩ := by
  have h2 : ∫ p in s ×ˢ t, F ⟨p.1, p.2⟩ = ∫ x in s, ∫ y in t, F ⟨x, y⟩ := by
    first
      | exact MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) hF
      | (rw [MeasureTheory.Measure.volume_eq_prod] at hF ⊢
         exact MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) hF)
  exact (radLog_setIntegral_reProdIm F s t).trans h2

/-- A bounded measurable function is integrable on a bounded box. -/
theorem radLog_integrableOn_box (F : ℂ → ℝ) (hFm : Measurable F) (M : ℝ) (hFb : ∀ z, |F z| ≤ M)
    (x₀ x₁ y₀ y₁ : ℝ) :
    MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) (Set.Ico x₀ x₁ ×ˢ Set.Ico y₀ y₁) := by
  have hgm : Measurable (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) := by
    first
      | exact hFm.comp Complex.measurableEquivRealProd.symm.measurable
      | exact hFm.comp Complex.equivRealProdCLM.symm.continuous.measurable
      | fun_prop
  have hfin : MeasureTheory.volume (Set.Ico x₀ x₁ ×ˢ Set.Ico y₀ y₁) < ⊤ := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top
  exact MeasureTheory.IntegrableOn.of_bound hfin hgm.aestronglyMeasurable M
    (Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]
      exact hFb _))

/-- One-dimensional periodicity: all periods have the same integral. -/
theorem radLog_periodic_Ico {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) (hf : ∀ y, f (y + d) = f y)
    (t₁ t₂ : ℝ) : ∫ y in Set.Ico t₁ (t₁ + d), f y = ∫ y in Set.Ico t₂ (t₂ + d), f y := by
  have hp : Function.Periodic f d := hf
  have h1 : ∫ y in Set.Ico t₁ (t₁ + d), f y = ∫ y in t₁..t₁ + d, f y := by
    rw [intervalIntegral.integral_of_le (show t₁ ≤ t₁ + d by linarith),
      MeasureTheory.integral_Ico_eq_integral_Ioc]
  have h2 : ∫ y in Set.Ico t₂ (t₂ + d), f y = ∫ y in t₂..t₂ + d, f y := by
    rw [intervalIntegral.integral_of_le (show t₂ ≤ t₂ + d by linarith),
      MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [h1, h2]
  exact hp.intervalIntegral_add_eq t₁ t₂

/-- Two-dimensional periodicity: all translates of the period box have the same integral. -/
theorem radLog_box_shift {d : ℝ} (hd : 0 < d) (F : ℂ → ℝ)
    (hint : ∀ x₀ y₀ : ℝ, MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩)
      (Set.Ico x₀ (x₀ + d) ×ˢ Set.Ico y₀ (y₀ + d)))
    (hx : ∀ x y : ℝ, F ⟨x + d, y⟩ = F ⟨x, y⟩) (hy : ∀ x y : ℝ, F ⟨x, y + d⟩ = F ⟨x, y⟩)
    (x₀ y₀ x₁ y₁ : ℝ) :
    ∫ z in Set.Ico x₀ (x₀ + d) ×ℂ Set.Ico y₀ (y₀ + d), F z =
      ∫ z in Set.Ico x₁ (x₁ + d) ×ℂ Set.Ico y₁ (y₁ + d), F z := by
  have hin : ∀ x : ℝ, ∫ y in Set.Ico y₀ (y₀ + d), F ⟨x, y⟩ =
      ∫ y in Set.Ico y₁ (y₁ + d), F ⟨x, y⟩ :=
    fun x => radLog_periodic_Ico hd (fun y => F ⟨x, y⟩) (fun y => hy x y) y₀ y₁
  have hfun : (fun x : ℝ => ∫ y in Set.Ico y₀ (y₀ + d), F ⟨x, y⟩) =
      fun x : ℝ => ∫ y in Set.Ico y₁ (y₁ + d), F ⟨x, y⟩ := funext hin
  have hper : ∀ x : ℝ, ∫ y in Set.Ico y₁ (y₁ + d), F ⟨x + d, y⟩ =
      ∫ y in Set.Ico y₁ (y₁ + d), F ⟨x, y⟩ := by
    intro x
    have hf : (fun y : ℝ => F ⟨x + d, y⟩) = fun y : ℝ => F ⟨x, y⟩ := funext fun y => hx x y
    exact congrArg (fun f : ℝ → ℝ => ∫ y in Set.Ico y₁ (y₁ + d), f y) hf
  calc ∫ z in Set.Ico x₀ (x₀ + d) ×ℂ Set.Ico y₀ (y₀ + d), F z
      = ∫ x in Set.Ico x₀ (x₀ + d), ∫ y in Set.Ico y₀ (y₀ + d), F ⟨x, y⟩ :=
        radLog_setIntegral_reProdIm_iter F _ _ (hint x₀ y₀)
    _ = ∫ x in Set.Ico x₀ (x₀ + d), ∫ y in Set.Ico y₁ (y₁ + d), F ⟨x, y⟩ :=
        congrArg (fun φ : ℝ → ℝ => ∫ x in Set.Ico x₀ (x₀ + d), φ x) hfun
    _ = ∫ x in Set.Ico x₁ (x₁ + d), ∫ y in Set.Ico y₁ (y₁ + d), F ⟨x, y⟩ :=
        radLog_periodic_Ico hd (fun x : ℝ => ∫ y in Set.Ico y₁ (y₁ + d), F ⟨x, y⟩) hper x₀ x₁
    _ = ∫ z in Set.Ico x₁ (x₁ + d) ×ℂ Set.Ico y₁ (y₁ + d), F z :=
        (radLog_setIntegral_reProdIm_iter F _ _ (hint x₁ y₁)).symm

theorem radLog_periodBox_eq (d : ℝ) : periodBox d = Set.Ico 0 (0 + d) ×ℂ Set.Ico 0 (0 + d) := by
  ext z
  rw [zero_add, Complex.mem_reProdIm, Set.mem_Ico, Set.mem_Ico]
  show (0 ≤ z.re ∧ z.re < d ∧ 0 ≤ z.im ∧ z.im < d) ↔ _
  exact and_assoc.symm

/-! ### Reduction of period integrals to planar integrals -/

theorem radLog_int_eq_zero {d x : ℝ} (hd : 0 < d) {m : ℤ} (hx : |x| ≤ d / 2)
    (hxm : |x - d * m| < d / 2) : m = 0 := by
  have h1 := abs_le.mp hx
  have h2 := abs_lt.mp hxm
  have hlt : (m : ℝ) < 1 := by
    by_contra hc
    have hc' : (1 : ℝ) ≤ m := not_lt.mp hc
    have : d * 1 ≤ d * m := mul_le_mul_of_nonneg_left hc' hd.le
    linarith [h1.2, h2.1]
  have hgt : (-1 : ℝ) < m := by
    by_contra hc
    have hc' : (m : ℝ) ≤ -1 := not_lt.mp hc
    have : d * m ≤ d * (-1) := mul_le_mul_of_nonneg_left hc' hd.le
    linarith [h1.1, h2.2]
  have hlt' : m < 1 := by exact_mod_cast hlt
  have hgt' : -1 < m := by exact_mod_cast hgt
  omega

/-- On the box centred at `c`, a torus distance `< b ≤ d / 4` is the planar distance. -/
theorem radLog_torusDist_eq_norm_of_box {d b : ℝ} (hd : 0 < d) (hb : 4 * b ≤ d) {c z : ℂ}
    (hre : |z.re - c.re| ≤ d / 2) (him : |z.im - c.im| ≤ d / 2) (h : torusDist d z c < b) :
    torusDist d z c = ‖z - c‖ := by
  obtain ⟨m₁, m₂, hm⟩ := nearLift_eq_add_latticePt d z c
  have hn := norm_sub_nearLift d z c
  rw [hm] at hn
  have hlt : ‖z - (c + latticePt d m₁ m₂)‖ < d / 2 := by
    rw [hn]
    linarith
  have hre' : |(z.re - c.re) - d * m₁| < d / 2 := by
    have e : (z - (c + latticePt d m₁ m₂)).re = (z.re - c.re) - d * m₁ := by
      rw [Complex.sub_re, Complex.add_re, radLog_latticePt_re]
      ring
    rw [← e]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
  have him' : |(z.im - c.im) - d * m₂| < d / 2 := by
    have e : (z - (c + latticePt d m₁ m₂)).im = (z.im - c.im) - d * m₂ := by
      rw [Complex.sub_im, Complex.add_im, radLog_latticePt_im]
      ring
    rw [← e]
    exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hlt
  have hm1 : m₁ = 0 := radLog_int_eq_zero hd hre hre'
  have hm2 : m₂ = 0 := radLog_int_eq_zero hd him him'
  subst hm1
  subst hm2
  rw [radLog_latticePt_zero, add_zero] at hn
  exact hn.symm

theorem radLog_mem_box_abs {d : ℝ} {c z : ℂ}
    (hz : z ∈ Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ Set.Ico (c.im - d / 2) (c.im - d / 2 + d)) :
    |z.re - c.re| ≤ d / 2 ∧ |z.im - c.im| ≤ d / 2 := by
  rw [Complex.mem_reProdIm, Set.mem_Ico, Set.mem_Ico] at hz
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

theorem radLog_G_torusDist_eq_of_box {d b : ℝ} (hd : 0 < d) (hb : 4 * b ≤ d) (c : ℂ)
    (G : ℝ → ℝ) (hG0 : ∀ ρ, b ≤ ρ → G ρ = 0) {z : ℂ}
    (hz : z ∈ Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ Set.Ico (c.im - d / 2) (c.im - d / 2 + d)) :
    G (torusDist d z c) = G ‖z - c‖ := by
  obtain ⟨hre, him⟩ := radLog_mem_box_abs hz
  by_cases h : torusDist d z c < b
  · rw [radLog_torusDist_eq_norm_of_box hd hb hre him h]
  · have h1 : b ≤ torusDist d z c := not_lt.mp h
    have h2 : b ≤ ‖z - c‖ := le_trans h1 (torusDist_le_norm_sub hd z c)
    rw [hG0 _ h1, hG0 _ h2]

theorem radLog_G_norm_eq_zero_of_not_box {d b : ℝ} (hd : 0 < d) (hb : 4 * b ≤ d) (c : ℂ)
    (G : ℝ → ℝ) (hG0 : ∀ ρ, b ≤ ρ → G ρ = 0) {z : ℂ}
    (hz : z ∉ Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ Set.Ico (c.im - d / 2) (c.im - d / 2 + d)) :
    G ‖z - c‖ = 0 := by
  apply hG0
  by_contra hlt
  have hlt' : ‖z - c‖ < b := not_le.mp hlt
  apply hz
  have h1 : |z.re - c.re| < d / 2 := by
    have := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re] at this
    linarith
  have h2 : |z.im - c.im| < d / 2 := by
    have := Complex.abs_im_le_norm (z - c)
    rw [Complex.sub_im] at this
    linarith
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  rw [Complex.mem_reProdIm, Set.mem_Ico, Set.mem_Ico]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The integral over the period box of a radial function of the torus distance to `c`, supported in
the `b`-neighbourhood with `4 b ≤ d`, is the planar integral of the radial function. -/
theorem radLog_integral_periodBox_radial {d b : ℝ} (hd : 0 < d) (hb : 4 * b ≤ d) (c : ℂ)
    (G : ℝ → ℝ) (hGm : Measurable G) (M : ℝ) (hGb : ∀ ρ, |G ρ| ≤ M)
    (hG0 : ∀ ρ, b ≤ ρ → G ρ = 0) :
    ∫ z in periodBox d, G (torusDist d z c) = ∫ w : ℂ, G ‖w‖ := by
  have hFm : Measurable (fun z : ℂ => G (torusDist d z c)) :=
    hGm.comp (radLog_continuous_torusDist hd c).measurable
  have hint : ∀ x₀ y₀ : ℝ, MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => G (torusDist d ⟨p.1, p.2⟩ c))
      (Set.Ico x₀ (x₀ + d) ×ˢ Set.Ico y₀ (y₀ + d)) :=
    fun x₀ y₀ => radLog_integrableOn_box (fun z : ℂ => G (torusDist d z c)) hFm M
      (fun z => hGb _) x₀ (x₀ + d) y₀ (y₀ + d)
  have hx : ∀ x y : ℝ, G (torusDist d ⟨x + d, y⟩ c) = G (torusDist d ⟨x, y⟩ c) := by
    intro x y
    rw [radLog_mk_add_re d x y, torusDist_add_latticePt_left hd]
  have hy : ∀ x y : ℝ, G (torusDist d ⟨x, y + d⟩ c) = G (torusDist d ⟨x, y⟩ c) := by
    intro x y
    rw [radLog_mk_add_im d x y, torusDist_add_latticePt_left hd]
  have hshift := radLog_box_shift hd (fun z : ℂ => G (torusDist d z c)) hint hx hy 0 0
    (c.re - d / 2) (c.im - d / 2)
  have hcongr : ∫ z in Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ
        Set.Ico (c.im - d / 2) (c.im - d / 2 + d), G (torusDist d z c) =
      ∫ z in Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ
        Set.Ico (c.im - d / 2) (c.im - d / 2 + d), G ‖z - c‖ := by
    apply MeasureTheory.setIntegral_congr_fun
      (radLog_measurableSet_reProdIm measurableSet_Ico measurableSet_Ico)
    intro z hz
    exact radLog_G_torusDist_eq_of_box hd hb c G hG0 hz
  have hzero : ∫ z in Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ
        Set.Ico (c.im - d / 2) (c.im - d / 2 + d), G ‖z - c‖ = ∫ z : ℂ, G ‖z - c‖ := by
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact radLog_G_norm_eq_zero_of_not_box hd hb c G hG0 hz
  have htrans : ∫ z : ℂ, G ‖z - c‖ = ∫ w : ℂ, G ‖w‖ :=
    MeasureTheory.integral_sub_right_eq_self (fun w : ℂ => G ‖w‖) c
  calc ∫ z in periodBox d, G (torusDist d z c)
      = ∫ z in Set.Ico 0 (0 + d) ×ℂ Set.Ico 0 (0 + d), G (torusDist d z c) := by
        rw [radLog_periodBox_eq d]
    _ = ∫ z in Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ
          Set.Ico (c.im - d / 2) (c.im - d / 2 + d), G (torusDist d z c) := hshift
    _ = ∫ z in Set.Ico (c.re - d / 2) (c.re - d / 2 + d) ×ℂ
          Set.Ico (c.im - d / 2) (c.im - d / 2 + d), G ‖z - c‖ := hcongr
    _ = ∫ z : ℂ, G ‖z - c‖ := hzero
    _ = ∫ w : ℂ, G ‖w‖ := htrans

/-! ### Polar coordinates -/

/-- The planar integral of a radial function. -/
theorem radLog_integral_radial (G : ℝ → ℝ) :
    ∫ w : ℂ, G ‖w‖ = 2 * Real.pi * ∫ ρ in Set.Ioi (0 : ℝ), ρ * G ρ := by
  have e1 : ∫ w : ℂ, G ‖w‖ = ∫ p in polarCoord.target, p.1 • G ‖Complex.polarCoord.symm p‖ :=
    (Complex.integral_comp_polarCoord_symm (fun w : ℂ => G ‖w‖)).symm
  have e2 : ∫ p in polarCoord.target, p.1 • G ‖Complex.polarCoord.symm p‖ =
      ∫ p in polarCoord.target, p.1 * G p.1 * 1 := by
    apply MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    show p.1 • G ‖Complex.polarCoord.symm p‖ = p.1 * G p.1 * 1
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul, mul_one]
  have e3 : ∫ p in polarCoord.target, p.1 * G p.1 * 1 =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * G p.1 * 1 := by
    first
      | rw [polarCoord_target]
      | rfl
  have e4 : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * G p.1 * 1 =
      (∫ x in Set.Ioi (0 : ℝ), x * G x) * ∫ _y in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    first
      | exact MeasureTheory.setIntegral_prod_mul (fun x : ℝ => x * G x) (fun _ : ℝ => (1 : ℝ))
          (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
      | (rw [MeasureTheory.Measure.volume_eq_prod]
         exact MeasureTheory.setIntegral_prod_mul (fun x : ℝ => x * G x) (fun _ : ℝ => (1 : ℝ))
           (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi))
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have e5 : ∫ _y in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hle, smul_eq_mul]
    ring
  rw [e1, e2, e3, e4, e5]
  ring

/-! ### The Dirichlet energy -/

theorem radLog_measurable_sqProfile (a b : ℝ) : Measurable (radLogSqProfile a b) := by
  have hthen : Measurable (fun ρ : ℝ => (ρ ^ 2)⁻¹) := by
    first
      | exact (measurable_id'.pow_const 2).fun_inv
      | exact (measurable_id'.pow_const 2).inv
      | fun_prop
  have hset : MeasurableSet {ρ : ℝ | a < ρ ∧ ρ < b} := by
    first
      | exact measurableSet_Ioo
      | exact (measurableSet_lt measurable_const measurable_id').inter
          (measurableSet_lt measurable_id' measurable_const)
  show Measurable (fun ρ : ℝ => if a < ρ ∧ ρ < b then (ρ ^ 2)⁻¹ else 0)
  exact Measurable.ite hset hthen measurable_const

theorem radLog_abs_sqProfile_le {a : ℝ} (ha : 0 < a) (b ρ : ℝ) :
    |radLogSqProfile a b ρ| ≤ (a ^ 2)⁻¹ := by
  unfold radLogSqProfile
  by_cases h : a < ρ ∧ ρ < b
  · rw [ite_eq_left h]
    have hρ : 0 < ρ := lt_trans ha h.1
    have hpos : 0 < (ρ ^ 2)⁻¹ := inv_pos.mpr (pow_pos hρ 2)
    rw [abs_of_pos hpos]
    exact inv_anti₀ (pow_pos ha 2) (pow_le_pow_left₀ ha.le h.1.le 2)
  · rw [ite_eq_right h, abs_zero]
    exact (inv_pos.mpr (pow_pos ha 2)).le

theorem radLog_sqProfile_of_ge (a : ℝ) {b ρ : ℝ} (h : b ≤ ρ) : radLogSqProfile a b ρ = 0 := by
  have hng : ¬ (a < ρ ∧ ρ < b) := fun h' => absurd h'.2 (not_lt.mpr h)
  unfold radLogSqProfile
  exact ite_eq_right hng

/-- Pointwise `|∇ radLog|² = radLogSqProfile (torusDist)`. -/
theorem radLog_grad_sq_eq {d a b : ℝ} (ha : 0 < a) (c z : ℂ) :
    radLogGrad d a b c 0 z ^ 2 + radLogGrad d a b c 1 z ^ 2 =
      radLogSqProfile a b (torusDist d z c) := by
  by_cases h : a < torusDist d z c ∧ torusDist d z c < b
  · have e0 : radLogGrad d a b c 0 z = -(sper d (z.re - c.re)) / torusDist d z c ^ 2 :=
      radLogGrad_of_mem 0 h
    have e1 : radLogGrad d a b c 1 z = -(sper d (z.im - c.im)) / torusDist d z c ^ 2 :=
      radLogGrad_of_mem 1 h
    have e2 : radLogSqProfile a b (torusDist d z c) = (torusDist d z c ^ 2)⁻¹ := by
      unfold radLogSqProfile
      exact ite_eq_left h
    have hT : torusDist d z c ^ 2 = sper d (z.re - c.re) ^ 2 + sper d (z.im - c.im) ^ 2 := by
      show Real.sqrt (sper d (z.re - c.re) ^ 2 + sper d (z.im - c.im) ^ 2) ^ 2 = _
      exact Real.sq_sqrt (by positivity)
    have hQ : 0 < torusDist d z c ^ 2 := pow_pos (lt_trans ha h.1) 2
    rw [e0, e1, e2, div_pow, div_pow, neg_sq, neg_sq, ← add_div, ← hT]
    first
      | (rw [pow_two (torusDist d z c ^ 2), ← div_div, div_self hQ.ne', one_div]; done)
      | (field_simp; ring)
      | field_simp
  · rw [radLogGrad_of_not_mem 0 h, radLogGrad_of_not_mem 1 h]
    have e2 : radLogSqProfile a b (torusDist d z c) = 0 := by
      unfold radLogSqProfile
      exact ite_eq_right h
    rw [e2]
    ring

theorem radLog_radial_sqProfile {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ ρ in Set.Ioi (0 : ℝ), ρ * radLogSqProfile a b ρ = Real.log (b / a) := by
  have e1 : ∫ ρ in Set.Ioi (0 : ℝ), ρ * radLogSqProfile a b ρ =
      ∫ ρ in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo a b) (fun ρ : ℝ => ρ⁻¹) ρ := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    show ρ * radLogSqProfile a b ρ = Set.indicator (Set.Ioo a b) (fun ρ : ℝ => ρ⁻¹) ρ
    by_cases h : a < ρ ∧ ρ < b
    · have hm : ρ ∈ Set.Ioo a b := h
      rw [Set.indicator_of_mem hm]
      show ρ * (if a < ρ ∧ ρ < b then (ρ ^ 2)⁻¹ else 0) = ρ⁻¹
      rw [ite_eq_left h, pow_two, mul_inv, mul_inv_cancel_left₀ hρ0.ne']
    · have hm : ρ ∉ Set.Ioo a b := h
      rw [Set.indicator_of_notMem hm]
      show ρ * (if a < ρ ∧ ρ < b then (ρ ^ 2)⁻¹ else 0) = 0
      rw [ite_eq_right h, mul_zero]
  have e2 : ∫ ρ in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo a b) (fun ρ : ℝ => ρ⁻¹) ρ =
      ∫ ρ in Set.Ioi (0 : ℝ) ∩ Set.Ioo a b, ρ⁻¹ :=
    MeasureTheory.setIntegral_indicator measurableSet_Ioo
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun ρ hρ => lt_trans ha hρ.1
  have e3 : Set.Ioi (0 : ℝ) ∩ Set.Ioo a b = Set.Ioo a b := Set.inter_eq_self_of_subset_right hsub
  have e4 : ∫ ρ in Set.Ioo a b, ρ⁻¹ = ∫ ρ in a..b, ρ⁻¹ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [e1, e2, e3, e4, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

/-- The Dirichlet energy over a period: `∫ |∇ radLog|² = 2π log (b/a)`. -/
theorem integral_radLogGrad_sq {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : 4 * b ≤ d)
    (c : ℂ) :
    ∫ z in periodBox d, (radLogGrad d a b c 0 z ^ 2 + radLogGrad d a b c 1 z ^ 2) = 2 * Real.pi * Real.log (b / a) := by
  have hpt : ∀ z : ℂ, radLogGrad d a b c 0 z ^ 2 + radLogGrad d a b c 1 z ^ 2 =
      radLogSqProfile a b (torusDist d z c) := fun z => radLog_grad_sq_eq ha c z
  have hfun : (fun z : ℂ => radLogGrad d a b c 0 z ^ 2 + radLogGrad d a b c 1 z ^ 2) =
      fun z : ℂ => radLogSqProfile a b (torusDist d z c) := funext hpt
  have h1 : ∫ z in periodBox d, (radLogGrad d a b c 0 z ^ 2 + radLogGrad d a b c 1 z ^ 2) =
      ∫ z in periodBox d, radLogSqProfile a b (torusDist d z c) :=
    congrArg (fun f : ℂ → ℝ => ∫ z in periodBox d, f z) hfun
  have h2 : ∫ z in periodBox d, radLogSqProfile a b (torusDist d z c) =
      ∫ w : ℂ, radLogSqProfile a b ‖w‖ :=
    radLog_integral_periodBox_radial hd hb c (radLogSqProfile a b)
      (radLog_measurable_sqProfile a b) ((a ^ 2)⁻¹) (radLog_abs_sqProfile_le ha b)
      (fun ρ hρ => radLog_sqProfile_of_ge a hρ)
  rw [h1, h2, radLog_integral_radial (radLogSqProfile a b), radLog_radial_sqProfile ha hab]

/-! ### The integral of the clamped logarithm -/

theorem radLog_radial_clampLog_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ ρ in Set.Ioi (0 : ℝ), ρ * clampLog a b ρ ≤ b ^ 2 / 2 * Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have e1 : ∫ ρ in Set.Ioi (0 : ℝ), ρ * clampLog a b ρ =
      ∫ ρ in Set.Ioi (0 : ℝ), Set.indicator (Set.Iic b) (fun ρ : ℝ => ρ * clampLog a b ρ) ρ := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro ρ _
    show ρ * clampLog a b ρ = Set.indicator (Set.Iic b) (fun ρ : ℝ => ρ * clampLog a b ρ) ρ
    by_cases h : ρ ≤ b
    · rw [Set.indicator_of_mem (show ρ ∈ Set.Iic b from h)]
    · rw [Set.indicator_of_notMem (show ρ ∉ Set.Iic b from h),
        radLog_clampLog_of_ge ha hab (le_of_lt (not_le.mp h)), mul_zero]
  have e2 : ∫ ρ in Set.Ioi (0 : ℝ), Set.indicator (Set.Iic b) (fun ρ : ℝ => ρ * clampLog a b ρ) ρ =
      ∫ ρ in Set.Ioi (0 : ℝ) ∩ Set.Iic b, ρ * clampLog a b ρ :=
    MeasureTheory.setIntegral_indicator measurableSet_Iic
  have e3 : Set.Ioi (0 : ℝ) ∩ Set.Iic b = Set.Ioc 0 b := Set.Ioi_inter_Iic
  have e4 : ∫ ρ in Set.Ioc (0 : ℝ) b, ρ * clampLog a b ρ = ∫ ρ in (0 : ℝ)..b, ρ * clampLog a b ρ :=
    (intervalIntegral.integral_of_le hb.le).symm
  have hcont : Continuous (fun ρ : ℝ => ρ * clampLog a b ρ) := by
    first
      | exact continuous_id'.fun_mul (radLog_continuous_clampLog ha b)
      | exact continuous_id'.mul (radLog_continuous_clampLog ha b)
  have hcont' : Continuous (fun ρ : ℝ => ρ * Real.log (b / a)) := by
    first
      | exact continuous_id'.fun_mul continuous_const
      | exact continuous_id'.mul continuous_const
  have hmono : ∫ ρ in (0 : ℝ)..b, ρ * clampLog a b ρ ≤ ∫ ρ in (0 : ℝ)..b, ρ * Real.log (b / a) :=
    intervalIntegral.integral_mono_on hb.le (hcont.intervalIntegrable 0 b)
      (hcont'.intervalIntegrable 0 b)
      (fun ρ hρ => mul_le_mul_of_nonneg_left (radLog_clampLog_le ha hab ρ) (Set.mem_Icc.mp hρ).1)
  have e5 : ∫ ρ in (0 : ℝ)..b, ρ * Real.log (b / a) = b ^ 2 / 2 * Real.log (b / a) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [e1, e2, e3, e4]
  linarith [hmono, e5]

/-- Its integral over a period. -/
theorem integral_radLog_le {d : ℝ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : 4 * b ≤ d) (c : ℂ) :
    ∫ z in periodBox d, radLog d a b c z ≤ Real.pi * b ^ 2 * Real.log (b / a) := by
  have hGb : ∀ ρ, |clampLog a b ρ| ≤ Real.log (b / a) := fun ρ => by
    rw [abs_of_nonneg (radLog_clampLog_nonneg ha hab ρ)]
    exact radLog_clampLog_le ha hab ρ
  have h1 : ∫ z in periodBox d, radLog d a b c z = ∫ w : ℂ, clampLog a b ‖w‖ :=
    radLog_integral_periodBox_radial hd hb c (clampLog a b)
      (radLog_continuous_clampLog ha b).measurable (Real.log (b / a)) hGb
      (fun ρ hρ => radLog_clampLog_of_ge ha hab hρ)
  rw [h1, radLog_integral_radial (clampLog a b)]
  have h2 := radLog_radial_clampLog_le ha hab
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc 2 * Real.pi * ∫ ρ in Set.Ioi (0 : ℝ), ρ * clampLog a b ρ
      ≤ 2 * Real.pi * (b ^ 2 / 2 * Real.log (b / a)) := mul_le_mul_of_nonneg_left h2 hpi
    _ = Real.pi * b ^ 2 * Real.log (b / a) := by ring

end BLT

end

module

public import BLTAudit.QuadSpline

@[expose] public section

/-!
# L4h2 (transfer route, File C). Quadratic-spline transfer of grid sequences

For `d > 0`, `M : ℕ` and coefficients `c : ℤ → ℝ` this file studies the spline sum
`splineSum d M c x = ∑_{|m| ≤ M} c m · χ (d x − m)`, where `χ = quadSpline` is the quadratic
B-spline of `BLTAudit/QuadSpline.lean` (roadmap item L4h2, transfer route). It proves:

* `contDiff_splineSum`, `continuous_splineSum`, `hasCompactSupport_splineSum`: `splineSum d M c`
  is a real `C¹` function with compact support, i.e. it lies in the continuum test class of L4f4;
* `deriv_splineSum`: `u' x = d ∑_m c m (hat (d x − m) − hat (d x − m − 1))`;
* `splineSum_kinetic`: if `c m = 0` whenever `|m| ≥ M − 2`, then
  `∫ u'² ≤ d ∑_m (c (m+1) − c m)²`;
* `splineSum_potential`: `∫ 4π² x² u² ≤ (1/d) ∑_m c m² · 4π² ((|m| + 2)/d)²`;
* `splineSum_sq_lower`: under the same support hypothesis,
  `(1/d) ∑_m c m² − (10/d) ∑_m (c (m+1) − c m)² ≤ ∫ u²`.

The proofs use a weighted Cauchy–Schwarz inequality for the partitions of unity formed by the hat
functions and the quadratic B-splines; for the mass lower bound, the variance identity on the
region where the B-splines sum to one, and the fact that two B-splines `χ (s − m)`, `χ (s − k)`
overlap only when `|m − k| ≤ 2`.

Not proved here: the passage from vectors on `ZMod (d*d)` to the coefficients `c`, any comparison
with `oscForm` or `oscQR`, any eigenvalue statement, and the lower limits L4h2 themselves; nothing
toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open MeasureTheory

/-- `splineSum d M c x = ∑_{|m| ≤ M} c m · χ (d x − m)`. -/
def splineSum (d : ℝ) (M : ℕ) (c : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * quadSpline (d * x - m)

/-! ### Elementary weighted inequalities -/

/-- Expansion of a weighted sum of squared deviations from a constant `A`. -/
theorem splineSum_weighted_expand {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (A : ℝ) :
    ∑ i ∈ s, w i * (a i - A) ^ 2 =
      ∑ i ∈ s, w i * a i ^ 2 - 2 * A * ∑ i ∈ s, w i * a i + A ^ 2 * ∑ i ∈ s, w i := by
  have h : ∀ i ∈ s, w i * (a i - A) ^ 2 =
      w i * a i ^ 2 - 2 * A * (w i * a i) + A ^ 2 * w i := fun i _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]

/-- Weighted Cauchy–Schwarz: for nonnegative weights of total mass at most one,
`(∑ w a)² ≤ ∑ w a²`. -/
theorem splineSum_weighted_sq_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, w i * (a i - ∑ j ∈ s, w j * a j) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  rw [splineSum_weighted_expand s w a] at h0
  have hA : 0 ≤ (∑ i ∈ s, w i * a i) ^ 2 := sq_nonneg _
  have h1 : (∑ i ∈ s, w i * a i) ^ 2 * ∑ i ∈ s, w i ≤ (∑ i ∈ s, w i * a i) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hW hA
  nlinarith [h0, h1]

/-! ### Reindexing sums over `[−M, M]` -/

/-- Shifting the summation index of a sum over `[−M, M]` by `j` does not change it, provided the
summand vanishes outside `[−M, M] ∩ [−M + j, M + j]`. -/
theorem splineSum_sum_shift (M : ℕ) (j : ℤ) (g : ℤ → ℝ)
    (hg : ∀ m : ℤ, g m ≠ 0 →
      (-(M : ℤ) + j ≤ m ∧ m ≤ (M : ℤ) + j) ∧ (-(M : ℤ) ≤ m ∧ m ≤ (M : ℤ))) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g (m + j) = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m := by
  have hmap : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g (m + j) =
      ∑ m ∈ Finset.Icc (-(M : ℤ) + j) ((M : ℤ) + j), g m := by
    first
      | (simp only [← Finset.map_add_right_Icc, Finset.sum_map, addRightEmbedding_apply]; done)
      | exact Finset.sum_nbij' (fun m : ℤ => m + j) (fun m : ℤ => m - j)
          (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
          (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
          (fun a _ => add_sub_cancel_right a j) (fun a _ => sub_add_cancel a j)
          (fun a _ => rfl)
  rw [hmap]
  have h1 : ∑ m ∈ Finset.Icc (-(M : ℤ) + j) ((M : ℤ) + j), g m =
      ∑ m ∈ Finset.Icc (-(M : ℤ) + j) ((M : ℤ) + j) ∪ Finset.Icc (-(M : ℤ)) M, g m := by
    refine Finset.sum_subset Finset.subset_union_left (fun x _ hx => ?_)
    by_contra hne
    exact hx (Finset.mem_Icc.mpr (hg x hne).1)
  have h2 : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m =
      ∑ m ∈ Finset.Icc (-(M : ℤ) + j) ((M : ℤ) + j) ∪ Finset.Icc (-(M : ℤ)) M, g m := by
    refine Finset.sum_subset Finset.subset_union_right (fun x _ hx => ?_)
    by_contra hne
    exact hx (Finset.mem_Icc.mpr (hg x hne).2)
  rw [h1, h2]

/-- Under the support hypothesis, a nonzero coefficient has index in `[−M + 3, M − 3]`. -/
theorem splineSum_coef_support {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) {m : ℤ} (h : c m ≠ 0) :
    -(M : ℤ) + 3 ≤ m ∧ m ≤ (M : ℤ) - 3 := by
  have h1 : |m| + 2 < (M : ℤ) := not_le.mp (fun h' => h (hc m h'))
  have h2 : |m| < (M : ℤ) - 2 := by linarith
  obtain ⟨h3, h4⟩ := abs_lt.mp h2
  constructor <;> omega

/-- Shifted sums of squared forward differences agree, for shifts `|j| ≤ 2`. -/
theorem splineSum_diff_shift {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) (j : ℤ) (hj1 : -2 ≤ j) (hj2 : j ≤ 2) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + j + 1) - c (m + j)) ^ 2 =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2 := by
  have hsupp : ∀ m : ℤ, (c (m + 1) - c m) ^ 2 ≠ 0 →
      (-(M : ℤ) + j ≤ m ∧ m ≤ (M : ℤ) + j) ∧ (-(M : ℤ) ≤ m ∧ m ≤ (M : ℤ)) := by
    intro m hm
    by_cases h0 : c m = 0
    · have h1 : c (m + 1) ≠ 0 := by
        intro h1
        apply hm
        simp [h0, h1]
      obtain ⟨a1, a2⟩ := splineSum_coef_support hc h1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    · obtain ⟨a1, a2⟩ := splineSum_coef_support hc h0
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  exact splineSum_sum_shift M j (fun m : ℤ => (c (m + 1) - c m) ^ 2) hsupp

/-- Backward and forward squared differences have the same sum. -/
theorem splineSum_diff_sq_reindex {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c m - c (m - 1)) ^ 2 =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2 := by
  have h := splineSum_diff_shift hc (-1) (by norm_num) (by norm_num)
  rw [← h]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have e1 : m + -1 + 1 = m := by ring
  have e2 : m + -1 = m - 1 := by ring
  rw [e1, e2]

/-! ### Regularity and support -/

/-- The spline sum is `C¹`. -/
theorem contDiff_splineSum (d : ℝ) (M : ℕ) (c : ℤ → ℝ) : ContDiff ℝ 1 (splineSum d M c) := by
  have h : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
      ContDiff ℝ 1 (fun x : ℝ => c m * quadSpline (d * x - m)) := by
    intro m _
    have h1 : ContDiff ℝ 1 (fun x : ℝ => d * x - (m : ℝ)) := by fun_prop
    have h2 : ContDiff ℝ 1 (fun x : ℝ => quadSpline (d * x - m)) :=
      contDiff_quadSpline.comp h1
    exact contDiff_const.mul h2
  show ContDiff ℝ 1 (fun x : ℝ => ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * quadSpline (d * x - m))
  exact ContDiff.sum h

/-- The spline sum is continuous. -/
theorem continuous_splineSum (d : ℝ) (M : ℕ) (c : ℤ → ℝ) : Continuous (splineSum d M c) :=
  (contDiff_splineSum d M c).continuous

/-- The spline sum vanishes outside `[(−M − 1)/d, (M + 2)/d]`, so it has compact support. -/
theorem hasCompactSupport_splineSum {d : ℝ} (hd : 0 < d) (M : ℕ) (c : ℤ → ℝ) :
    HasCompactSupport (splineSum d M c) := by
  refine HasCompactSupport.intro
    (isCompact_Icc : IsCompact (Set.Icc ((-(M : ℝ) - 1) / d) (((M : ℝ) + 2) / d))) ?_
  intro x hx
  by_contra hne
  have hne' : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * quadSpline (d * x - m) ≠ 0 := hne
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  obtain ⟨h1, h2⟩ := quadSpline_ne_zero (right_ne_zero_of_mul hm0)
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  have hm1' : -(M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2' : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm2
  have hlo : (-(M : ℝ) - 1) / d ≤ x := by
    rw [div_le_iff₀ hd]
    linarith
  have hup : x ≤ ((M : ℝ) + 2) / d := by
    rw [le_div_iff₀ hd]
    linarith
  exact hx (Set.mem_Icc.mpr ⟨hlo, hup⟩)

/-- The derivative of the spline sum, unsimplified. -/
theorem hasDerivAt_splineSum (d : ℝ) (M : ℕ) (c : ℤ → ℝ) (x : ℝ) :
    HasDerivAt (splineSum d M c)
      (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        c m * ((hatFn (d * x - m) - hatFn (d * x - m - 1)) * d)) x := by
  have h : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
      HasDerivAt (fun y : ℝ => c m * quadSpline (d * y - m))
        (c m * ((hatFn (d * x - m) - hatFn (d * x - m - 1)) * d)) x := by
    intro m _
    have h1 : HasDerivAt (fun y : ℝ => d * y) (d * 1) x := (hasDerivAt_id' x).const_mul d
    rw [mul_one] at h1
    have hin : HasDerivAt (fun y : ℝ => d * y - (m : ℝ)) d x := h1.sub_const (m : ℝ)
    have hq : HasDerivAt quadSpline (hatFn (d * x - m) - hatFn (d * x - m - 1)) (d * x - m) :=
      hasDerivAt_quadSpline (d * x - m)
    have hcomp : HasDerivAt (quadSpline ∘ fun y : ℝ => d * y - (m : ℝ))
        ((hatFn (d * x - m) - hatFn (d * x - m - 1)) * d) x := HasDerivAt.comp x hq hin
    exact hcomp.const_mul (c m)
  show HasDerivAt (fun y : ℝ => ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * quadSpline (d * y - m)) _ x
  exact HasDerivAt.fun_sum h

/-- The derivative of the spline sum. -/
theorem deriv_splineSum (d : ℝ) (M : ℕ) (c : ℤ → ℝ) (x : ℝ) :
    deriv (splineSum d M c) x =
      d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * (hatFn (d * x - m) - hatFn (d * x - m - 1)) := by
  rw [(hasDerivAt_splineSum d M c x).deriv, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => by ring)

/-! ### Integrals of affine translates -/

/-- `x ↦ χ (d x − a)` is integrable. -/
theorem splineSum_integrable_quad {d : ℝ} (hd : 0 < d) (a : ℝ) :
    Integrable (fun x : ℝ => quadSpline (d * x - a)) := by
  have h : ∫ x : ℝ, quadSpline (d * x - a) ≠ 0 := by
    rw [integral_quadSpline_affine hd a]
    exact (div_pos one_pos hd).ne'
  exact Integrable.of_integral_ne_zero h

/-- `x ↦ hat (d x − a)` is integrable. -/
theorem splineSum_integrable_hat {d : ℝ} (hd : 0 < d) (a : ℝ) :
    Integrable (fun x : ℝ => hatFn (d * x - a)) := by
  have h : ∫ x : ℝ, hatFn (d * x - a) ≠ 0 := by
    rw [integral_hatFn_affine hd a]
    exact (div_pos one_pos hd).ne'
  exact Integrable.of_integral_ne_zero h

/-- Finite combinations of the translates `χ (d x − m)` are integrable. -/
theorem splineSum_integrable_comb_quad {d : ℝ} (hd : 0 < d) (s : Finset ℤ) (a : ℤ → ℝ) :
    Integrable (fun x : ℝ => ∑ m ∈ s, a m * quadSpline (d * x - m)) :=
  integrable_finsetSum s (fun m _ => (splineSum_integrable_quad hd (m : ℝ)).const_mul (a m))

/-- Finite combinations of the translates `hat (d x − m)` are integrable. -/
theorem splineSum_integrable_comb_hat {d : ℝ} (hd : 0 < d) (s : Finset ℤ) (a : ℤ → ℝ) :
    Integrable (fun x : ℝ => ∑ m ∈ s, a m * hatFn (d * x - m)) :=
  integrable_finsetSum s (fun m _ => (splineSum_integrable_hat hd (m : ℝ)).const_mul (a m))

/-- `∫ ∑ a m χ (d x − m) dx = (1/d) ∑ a m`. -/
theorem splineSum_integral_comb_quad {d : ℝ} (hd : 0 < d) (s : Finset ℤ) (a : ℤ → ℝ) :
    ∫ x : ℝ, ∑ m ∈ s, a m * quadSpline (d * x - m) = 1 / d * ∑ m ∈ s, a m := by
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_const_mul, integral_quadSpline_affine hd]
    ring
  · intro m _
    exact (splineSum_integrable_quad hd (m : ℝ)).const_mul (a m)

/-- `∫ ∑ a m hat (d x − m) dx = (1/d) ∑ a m`. -/
theorem splineSum_integral_comb_hat {d : ℝ} (hd : 0 < d) (s : Finset ℤ) (a : ℤ → ℝ) :
    ∫ x : ℝ, ∑ m ∈ s, a m * hatFn (d * x - m) = 1 / d * ∑ m ∈ s, a m := by
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_const_mul, integral_hatFn_affine hd]
    ring
  · intro m _
    exact (splineSum_integrable_hat hd (m : ℝ)).const_mul (a m)

/-- The square of the spline sum is integrable. -/
theorem splineSum_sq_integrable {d : ℝ} (hd : 0 < d) (M : ℕ) (c : ℤ → ℝ) :
    Integrable (fun x : ℝ => splineSum d M c x ^ 2) := by
  have hcont : Continuous (fun x : ℝ => splineSum d M c x ^ 2) :=
    (continuous_splineSum d M c).pow 2
  have hsupp : HasCompactSupport (fun x : ℝ => splineSum d M c x ^ 2) := by
    have h : HasCompactSupport (splineSum d M c * splineSum d M c) :=
      (hasCompactSupport_splineSum hd M c).mul_right
    change HasCompactSupport (fun x => splineSum d M c x * splineSum d M c x) at h
    simpa only [pow_two] using h
  exact hcont.integrable_of_hasCompactSupport hsupp

/-! ### Kinetic energy -/

/-- Summation by parts in the derivative: `∑ c_m (hat_m − hat_{m+1}) = ∑ hat_m (c_m − c_{m−1})`. -/
theorem splineSum_deriv_reindex {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) (s : ℝ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * (hatFn (s - m) - hatFn (s - m - 1)) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, hatFn (s - m) * (c m - c (m - 1)) := by
  have hsupp : ∀ m : ℤ, c (m - 1) * hatFn (s - m) ≠ 0 →
      (-(M : ℤ) + 1 ≤ m ∧ m ≤ (M : ℤ) + 1) ∧ (-(M : ℤ) ≤ m ∧ m ≤ (M : ℤ)) := by
    intro m hm
    obtain ⟨a1, a2⟩ := splineSum_coef_support hc (left_ne_zero_of_mul hm)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have hshift : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c (m + 1 - 1) * hatFn (s - ((m + 1 : ℤ) : ℝ)) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c (m - 1) * hatFn (s - m) :=
    splineSum_sum_shift M 1 (fun m : ℤ => c (m - 1) * hatFn (s - m)) hsupp
  have e1 : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * hatFn (s - m - 1) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c (m - 1) * hatFn (s - m) := by
    rw [← hshift]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e2 : s - ((m + 1 : ℤ) : ℝ) = s - m - 1 := by push_cast; ring
    rw [add_sub_cancel_right, e2]
  calc ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * (hatFn (s - m) - hatFn (s - m - 1))
      = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * hatFn (s - m) -
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * hatFn (s - m - 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun m _ => by ring)
    _ = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * hatFn (s - m) -
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c (m - 1) * hatFn (s - m) := by rw [e1]
    _ = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, hatFn (s - m) * (c m - c (m - 1)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun m _ => by ring)

/-- Pointwise kinetic bound: `u'² ≤ d² ∑ (c_m − c_{m−1})² hat (d x − m)`. -/
theorem splineSum_deriv_sq_le (d : ℝ) {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) (x : ℝ) :
    (deriv (splineSum d M c) x) ^ 2 ≤
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, d ^ 2 * (c m - c (m - 1)) ^ 2 * hatFn (d * x - m) := by
  rw [deriv_splineSum, splineSum_deriv_reindex hc (d * x)]
  have hcs : (∑ m ∈ Finset.Icc (-(M : ℤ)) M, hatFn (d * x - m) * (c m - c (m - 1))) ^ 2 ≤
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, hatFn (d * x - m) * (c m - c (m - 1)) ^ 2 :=
    splineSum_weighted_sq_le (Finset.Icc (-(M : ℤ)) M) (fun m : ℤ => hatFn (d * x - m))
      (fun m : ℤ => c m - c (m - 1)) (fun m _ => hatFn_nonneg _) (sum_hatFn_le_one _ _ _)
  have hR : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, d ^ 2 * (c m - c (m - 1)) ^ 2 * hatFn (d * x - m) =
      d ^ 2 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, hatFn (d * x - m) * (c m - c (m - 1)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hR, mul_pow]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg d)

/-- Kinetic energy: at most the discrete kinetic energy. -/
theorem splineSum_kinetic {d : ℝ} (hd : 0 < d) {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) :
    ∫ x, (deriv (splineSum d M c) x) ^ 2 ≤ d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2 := by
  have hnn : ∀ x : ℝ, 0 ≤ (deriv (splineSum d M c) x) ^ 2 := fun x => sq_nonneg _
  have h1 : ∫ x, (deriv (splineSum d M c) x) ^ 2 ≤
      ∫ x : ℝ, ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        d ^ 2 * (c m - c (m - 1)) ^ 2 * hatFn (d * x - m) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
      (splineSum_integrable_comb_hat hd _ _)
      (Filter.Eventually.of_forall (splineSum_deriv_sq_le d hc))
  rw [splineSum_integral_comb_hat hd, ← Finset.mul_sum] at h1
  rw [← splineSum_diff_sq_reindex hc]
  have hd0 : d ≠ 0 := hd.ne'
  calc ∫ x, (deriv (splineSum d M c) x) ^ 2
      ≤ 1 / d * (d ^ 2 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c m - c (m - 1)) ^ 2) := h1
    _ = d * (∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c m - c (m - 1)) ^ 2) * (d / d) := by ring
    _ = d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c m - c (m - 1)) ^ 2 := by
        rw [div_self hd0, mul_one]

/-! ### Potential energy -/

/-- `u² ≤ ∑ χ (d x − m) c_m²` (the B-splines form a partition of unity from below). -/
theorem splineSum_sq_le (d : ℝ) (M : ℕ) (c : ℤ → ℝ) (x : ℝ) :
    (splineSum d M c x) ^ 2 ≤
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, quadSpline (d * x - m) * c m ^ 2 := by
  have e : splineSum d M c x = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, quadSpline (d * x - m) * c m := by
    unfold splineSum
    exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  rw [e]
  exact splineSum_weighted_sq_le (Finset.Icc (-(M : ℤ)) M) (fun m : ℤ => quadSpline (d * x - m)) c
    (fun m _ => quadSpline_nonneg _) (sum_quadSpline_le_one _ _ _)

/-- On the support of `χ (d x − m)`, `x² ≤ ((|m| + 2)/d)²`. -/
theorem splineSum_x_sq_mul_quad_le {d : ℝ} (hd : 0 < d) (m : ℤ) (x : ℝ) :
    x ^ 2 * quadSpline (d * x - m) ≤ ((|(m : ℝ)| + 2) / d) ^ 2 * quadSpline (d * x - m) := by
  by_cases h : quadSpline (d * x - m) = 0
  · simp only [h, mul_zero, le_refl]
  · obtain ⟨h1, h2⟩ := quadSpline_ne_zero h
    have hm1 : (m : ℝ) ≤ |(m : ℝ)| := le_abs_self _
    have hm2 : -|(m : ℝ)| ≤ (m : ℝ) := neg_abs_le _
    have hup : x ≤ (|(m : ℝ)| + 2) / d := by
      rw [le_div_iff₀ hd]
      linarith
    have hlo : -((|(m : ℝ)| + 2) / d) ≤ x := by
      have e : -((|(m : ℝ)| + 2) / d) = (-|(m : ℝ)| - 2) / d := by ring
      rw [e, div_le_iff₀ hd]
      linarith
    exact mul_le_mul_of_nonneg_right (sq_le_sq' hlo hup) (quadSpline_nonneg _)

/-- Pointwise potential bound. -/
theorem splineSum_potential_pointwise {d : ℝ} (hd : 0 < d) (M : ℕ) (c : ℤ → ℝ) (x : ℝ) :
    4 * Real.pi ^ 2 * x ^ 2 * (splineSum d M c x) ^ 2 ≤
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        c m ^ 2 * (4 * Real.pi ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) * quadSpline (d * x - m) := by
  have hK : 0 ≤ 4 * Real.pi ^ 2 * x ^ 2 := by positivity
  calc 4 * Real.pi ^ 2 * x ^ 2 * (splineSum d M c x) ^ 2
      ≤ 4 * Real.pi ^ 2 * x ^ 2 *
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M, quadSpline (d * x - m) * c m ^ 2 :=
        mul_le_mul_of_nonneg_left (splineSum_sq_le d M c x) hK
    _ = ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          4 * Real.pi ^ 2 * x ^ 2 * (quadSpline (d * x - m) * c m ^ 2) := Finset.mul_sum _ _ _
    _ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          c m ^ 2 * (4 * Real.pi ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) * quadSpline (d * x - m) := by
        apply Finset.sum_le_sum
        intro m _
        have hx := splineSum_x_sq_mul_quad_le hd m x
        have hcp : 0 ≤ 4 * Real.pi ^ 2 * c m ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hx hcp
        calc 4 * Real.pi ^ 2 * x ^ 2 * (quadSpline (d * x - m) * c m ^ 2)
            = 4 * Real.pi ^ 2 * c m ^ 2 * (x ^ 2 * quadSpline (d * x - m)) := by ring
          _ ≤ 4 * Real.pi ^ 2 * c m ^ 2 *
                (((|(m : ℝ)| + 2) / d) ^ 2 * quadSpline (d * x - m)) := hmul
          _ = c m ^ 2 * (4 * Real.pi ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) *
                quadSpline (d * x - m) := by ring

/-- Potential energy: the weight `x²` is at most `((|m| + 2)/d)²` on the support of `χ (d x − m)`. -/
theorem splineSum_potential {d : ℝ} (hd : 0 < d) (M : ℕ) (c : ℤ → ℝ) :
    ∫ x, 4 * Real.pi ^ 2 * x ^ 2 * (splineSum d M c x) ^ 2 ≤
      1 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m ^ 2 * (4 * Real.pi ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) := by
  have hnn : ∀ x : ℝ, 0 ≤ 4 * Real.pi ^ 2 * x ^ 2 * (splineSum d M c x) ^ 2 :=
    fun x => by positivity
  rw [← splineSum_integral_comb_quad hd]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
    (splineSum_integrable_comb_quad hd _ _)
    (Filter.Eventually.of_forall (splineSum_potential_pointwise hd M c))

/-! ### Mass from below -/

/-- The local squared-difference sum `∑_{0 < |j| ≤ 2} (c m − c (m + j))²`. -/
def splineSumLocalVar (c : ℤ → ℝ) (m : ℤ) : ℝ :=
  (c m - c (m - 2)) ^ 2 + (c m - c (m - 1)) ^ 2 + (c m - c (m + 1)) ^ 2 + (c m - c (m + 2)) ^ 2

/-- `splineSumLocalVar c m ≥ 0`. -/
theorem splineSumLocalVar_nonneg (c : ℤ → ℝ) (m : ℤ) : 0 ≤ splineSumLocalVar c m := by
  unfold splineSumLocalVar
  positivity

/-- Two B-splines `χ (s − m)`, `χ (s − k)` overlap only if `|m − k| ≤ 2`; then
`(c m − c k)² ≤ splineSumLocalVar c m`. -/
theorem splineSum_diff_sq_le_localVar (c : ℤ → ℝ) {s : ℝ} {m k : ℤ}
    (hm : quadSpline (s - m) ≠ 0) (hk : quadSpline (s - k) ≠ 0) :
    (c m - c k) ^ 2 ≤ splineSumLocalVar c m := by
  obtain ⟨hm1, hm2⟩ := quadSpline_ne_zero hm
  obtain ⟨hk1, hk2⟩ := quadSpline_ne_zero hk
  have h1 : ((k - m : ℤ) : ℝ) < 3 := by push_cast; linarith
  have h2 : ((m - k : ℤ) : ℝ) < 3 := by push_cast; linarith
  have h1' : k - m < 3 := by exact_mod_cast h1
  have h2' : m - k < 3 := by exact_mod_cast h2
  have hcases : k = m - 2 ∨ k = m - 1 ∨ k = m ∨ k = m + 1 ∨ k = m + 2 := by omega
  unfold splineSumLocalVar
  have q1 := sq_nonneg (c m - c (m - 2))
  have q2 := sq_nonneg (c m - c (m - 1))
  have q3 := sq_nonneg (c m - c (m + 1))
  have q4 := sq_nonneg (c m - c (m + 2))
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> linarith

/-- The local squared-difference sum against forward differences. -/
theorem splineSum_localVar_le (c : ℤ → ℝ) (m : ℤ) :
    splineSumLocalVar c m ≤
      2 * (c (m + -2 + 1) - c (m + -2)) ^ 2 + 3 * (c (m + -1 + 1) - c (m + -1)) ^ 2 +
        3 * (c (m + 1) - c m) ^ 2 + 2 * (c (m + 1 + 1) - c (m + 1)) ^ 2 := by
  have e1 : m + -2 + 1 = m - 1 := by ring
  have e2 : m + -2 = m - 2 := by ring
  have e3 : m + -1 + 1 = m := by ring
  have e4 : m + -1 = m - 1 := by ring
  have e5 : m + 1 + 1 = m + 2 := by ring
  rw [e1, e2, e3, e4, e5]
  unfold splineSumLocalVar
  linarith [sq_nonneg (2 * c (m - 1) - c (m - 2) - c m),
    sq_nonneg (2 * c (m + 1) - c m - c (m + 2))]

/-- `∑ splineSumLocalVar c m ≤ 10 ∑ (c (m+1) − c m)²` under the support hypothesis. -/
theorem splineSum_localVar_sum_le {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, splineSumLocalVar c m ≤
      10 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2 := by
  have hA := splineSum_diff_shift hc (-2) (by norm_num) (by norm_num)
  have hB := splineSum_diff_shift hc (-1) (by norm_num) (by norm_num)
  have hE := splineSum_diff_shift hc 1 (by norm_num) (by norm_num)
  calc ∑ m ∈ Finset.Icc (-(M : ℤ)) M, splineSumLocalVar c m
      ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          (2 * (c (m + -2 + 1) - c (m + -2)) ^ 2 + 3 * (c (m + -1 + 1) - c (m + -1)) ^ 2 +
            3 * (c (m + 1) - c m) ^ 2 + 2 * (c (m + 1 + 1) - c (m + 1)) ^ 2) :=
        Finset.sum_le_sum (fun m _ => splineSum_localVar_le c m)
    _ = 2 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + -2 + 1) - c (m + -2)) ^ 2 +
          3 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + -1 + 1) - c (m + -1)) ^ 2 +
          3 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2 +
          2 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1 + 1) - c (m + 1)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ = 10 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2 := by
        rw [hA, hB, hE]
        ring

/-- Abstract mass lower bound: for weights summing to one, if `(c m − c k)² ≤ T m` whenever both
weights are nonzero, then `∑ (c m² − T m) w m ≤ (∑ c m w m)²`. -/
theorem splineSum_abstract_lower (I : Finset ℤ) (w c T : ℤ → ℝ)
    (hw : ∀ m ∈ I, 0 ≤ w m) (hW : ∑ m ∈ I, w m = 1)
    (hloc : ∀ m ∈ I, ∀ k ∈ I, w m ≠ 0 → w k ≠ 0 → (c m - c k) ^ 2 ≤ T m) :
    ∑ m ∈ I, (c m ^ 2 - T m) * w m ≤ (∑ m ∈ I, c m * w m) ^ 2 := by
  have hwc : ∑ m ∈ I, w m * c m = ∑ m ∈ I, c m * w m :=
    Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  have hexp : ∑ m ∈ I, w m * (c m - ∑ k ∈ I, c k * w k) ^ 2 =
      ∑ m ∈ I, w m * c m ^ 2 - (∑ m ∈ I, c m * w m) ^ 2 := by
    rw [splineSum_weighted_expand I w c, hwc, hW]
    ring
  have hterm : ∀ m ∈ I, w m * (c m - ∑ k ∈ I, c k * w k) ^ 2 ≤ T m * w m := by
    intro m hm
    by_cases hwm : w m = 0
    · simp only [hwm, zero_mul, mul_zero, le_refl]
    · have hdiff : c m - ∑ k ∈ I, c k * w k = ∑ k ∈ I, w k * (c m - c k) := by
        have e : ∀ k ∈ I, w k * (c m - c k) = w k * c m - c k * w k := fun k _ => by ring
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hW, one_mul]
      have hcs : (∑ k ∈ I, w k * (c m - c k)) ^ 2 ≤ ∑ k ∈ I, w k * (c m - c k) ^ 2 :=
        splineSum_weighted_sq_le I w (fun k : ℤ => c m - c k) hw hW.le
      have hbound : ∑ k ∈ I, w k * (c m - c k) ^ 2 ≤ ∑ k ∈ I, w k * T m := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hwk : w k = 0
        · simp only [hwk, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hloc m hm k hk hwm hwk) (hw k hk)
      have hsumT : ∑ k ∈ I, w k * T m = T m := by
        rw [← Finset.sum_mul, hW, one_mul]
      have hsq : (c m - ∑ k ∈ I, c k * w k) ^ 2 ≤ T m := by
        rw [hdiff]
        linarith
      calc w m * (c m - ∑ k ∈ I, c k * w k) ^ 2 ≤ w m * T m :=
            mul_le_mul_of_nonneg_left hsq (hw m hm)
        _ = T m * w m := mul_comm _ _
  have hsum := Finset.sum_le_sum hterm
  have hsplit : ∑ m ∈ I, (c m ^ 2 - T m) * w m =
      ∑ m ∈ I, w m * c m ^ 2 - ∑ m ∈ I, T m * w m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hsplit]
  linarith

/-- If some term `c m χ (s − m)` is nonzero, then `s` lies where the B-splines sum to one. -/
theorem splineSum_region {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) {s : ℝ} {m : ℤ}
    (hcm : c m ≠ 0) (hq : quadSpline (s - m) ≠ 0) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, quadSpline (s - k) = 1 := by
  obtain ⟨h1, h2⟩ := splineSum_coef_support hc hcm
  obtain ⟨q1, q2⟩ := quadSpline_ne_zero hq
  have h1' : -(M : ℝ) + 3 ≤ (m : ℝ) := by
    have h : ((-(M : ℤ) + 3 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr h1
    push_cast at h
    linarith
  have h2' : (m : ℝ) ≤ (M : ℝ) - 3 := by
    have h : (m : ℝ) ≤ (((M : ℤ) - 3 : ℤ) : ℝ) := Int.cast_le.mpr h2
    push_cast at h
    linarith
  apply sum_quadSpline_eq_one
  · push_cast
    linarith
  · push_cast
    linarith

/-- Pointwise mass lower bound:
`∑ (c m² − splineSumLocalVar c m) χ (s − m) ≤ (∑ c m χ (s − m))²`. -/
theorem splineSum_lower_pointwise {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) (s : ℝ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c m ^ 2 - splineSumLocalVar c m) * quadSpline (s - m) ≤
      (∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m * quadSpline (s - m)) ^ 2 := by
  by_cases hW : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, quadSpline (s - m) = 1
  · exact splineSum_abstract_lower (Finset.Icc (-(M : ℤ)) M) (fun m : ℤ => quadSpline (s - m)) c
      (splineSumLocalVar c) (fun m _ => quadSpline_nonneg _) hW
      (fun m _ k _ hm hk => splineSum_diff_sq_le_localVar c hm hk)
  · have hz : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, c m * quadSpline (s - m) = 0 := by
      intro m _
      by_contra hne
      exact hW (splineSum_region hc (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
    have h1 : ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        (c m ^ 2 - splineSumLocalVar c m) * quadSpline (s - m) ≤ 0 := by
      apply Finset.sum_nonpos
      intro m hm
      have e : (c m ^ 2 - splineSumLocalVar c m) * quadSpline (s - m) =
          c m * (c m * quadSpline (s - m)) - splineSumLocalVar c m * quadSpline (s - m) := by
        ring
      rw [e, hz m hm, mul_zero, zero_sub, neg_nonpos]
      exact mul_nonneg (splineSumLocalVar_nonneg c m) (quadSpline_nonneg _)
    exact h1.trans (sq_nonneg _)

/-- Mass from below. -/
theorem splineSum_sq_lower {d : ℝ} (hd : 0 < d) {M : ℕ} {c : ℤ → ℝ}
    (hc : ∀ m : ℤ, (M : ℤ) ≤ |m| + 2 → c m = 0) :
    1 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m ^ 2
        - 10 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2
      ≤ ∫ x, (splineSum d M c x) ^ 2 := by
  have hint : ∫ x : ℝ, ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        (c m ^ 2 - splineSumLocalVar c m) * quadSpline (d * x - m) ≤
      ∫ x : ℝ, (splineSum d M c x) ^ 2 :=
    integral_mono (splineSum_integrable_comb_quad hd _ _) (splineSum_sq_integrable hd M c)
      (fun x => splineSum_lower_pointwise hc (d * x))
  rw [splineSum_integral_comb_quad hd, Finset.sum_sub_distrib] at hint
  have hT := splineSum_localVar_sum_le hc
  have hd1 : 0 ≤ 1 / d := (div_pos one_pos hd).le
  calc 1 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m ^ 2
        - 10 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2
      = 1 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m ^ 2
          - 1 / d * (10 * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (c (m + 1) - c m) ^ 2) := by ring
    _ ≤ 1 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m ^ 2
          - 1 / d * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, splineSumLocalVar c m :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hT hd1) _
    _ = 1 / d * (∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m ^ 2
          - ∑ m ∈ Finset.Icc (-(M : ℤ)) M, splineSumLocalVar c m) := by ring
    _ ≤ ∫ x, (splineSum d M c x) ^ 2 := hint

end BLT

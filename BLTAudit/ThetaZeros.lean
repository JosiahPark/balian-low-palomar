module

public import BLTAudit.ThetaQuotient

@[expose] public section

/-!
# K2f. `θ = c · P` and the zeros of `θ`

With `θ = thetaI` (H6, K1), `P = thetaProd` (K2c), `thetaQuot = θ / P` (K2e, entire and
`1`- and `i`-periodic) and `z₀ = zakZeroPt`, this file proves:

* `exists_reduce`: every `z : ℂ` is `w + m + n i` with `m n : ℤ` and `w` in the unit square
  (`w = (re z − ⌊re z⌋) + (im z − ⌊im z⌋) i`);
* `exists_bound_thetaQuot`, `isBounded_range_thetaQuot`: `thetaQuot` is bounded (continuous on the
  compact square, `IsCompact.exists_bound_of_continuousOn`, and the shifts of K2e);
* `thetaQuot_eq_thetaConst`: `thetaQuot z = c` for all `z`, `c = thetaConst = thetaQuot 0`, by
  Liouville (`Differentiable.apply_eq_apply_of_bounded`);
* `thetaI_eq_mul_thetaProd`: `θ z = c · P z` for all `z`;
* `thetaConst_ne_zero`: `c ≠ 0` (otherwise `θ` vanishes identically, against `θ′ (z₀) ≠ 0` of H6);
* `thetaI_eq_zero_iff` (K2): `θ z = 0 ↔ ∃ m n : ℤ, z = z₀ + m + n i`, with `thetaProd_eq_zero_iff`
  of K2c, and the same statement for Mathlib's `jacobiTheta₂ z i` (`jacobiTheta₂_I_eq_zero_iff`).

Convention: the roadmap proves `c ≠ 0` from `θ (0) = jacobiTheta i ≠ 0`; here it is shown from
`θ′ (z₀) ≠ 0` (`thetaI'_zakZeroPt_ne_zero` of H6), which needs no estimate of `jacobiTheta`.

What this file does NOT prove: the value of `c` (the Jacobi triple product constant), nor [HZ]
(`GaussZeroUnique`, item K3: that `y − x i = z₀ + m + n i` with `0 ≤ x, y < 1` forces `m = n = 0`,
and the bridge `gaussZeroUnique_iff_theta` of H8). Hence it proves nothing toward [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- Every `z` is `w + m + n i` with `m n : ℤ` and `0 ≤ re w, im w ≤ 1`. -/
theorem exists_reduce (z : ℂ) :
    ∃ (w : ℂ) (m n : ℤ), 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 ∧
      z = w + m + n * Complex.I := by
  refine ⟨⟨z.re - ⌊z.re⌋, z.im - ⌊z.im⌋⟩, ⌊z.re⌋, ⌊z.im⌋, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ z.re - ⌊z.re⌋
    exact sub_nonneg.mpr (Int.floor_le z.re)
  · show z.re - ⌊z.re⌋ ≤ 1
    linarith [Int.lt_floor_add_one z.re]
  · show 0 ≤ z.im - ⌊z.im⌋
    exact sub_nonneg.mpr (Int.floor_le z.im)
  · show z.im - ⌊z.im⌋ ≤ 1
    linarith [Int.lt_floor_add_one z.im]
  · apply Complex.ext
    · first
        | (simp
           done)
        | (simp
           ring)
    · first
        | (simp
           done)
        | (simp
           ring)

/-- **K2f.** `thetaQuot` is bounded: it is continuous on the compact unit square, and
`thetaQuot (w + m + n i) = thetaQuot w`. -/
theorem exists_bound_thetaQuot : ∃ M : ℝ, ∀ z : ℂ, ‖thetaQuot z‖ ≤ M := by
  have hf : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    first
      | fun_prop
      | exact (Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hg : Continuous fun p : ℝ × ℝ => thetaQuot ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    continuous_thetaQuot.comp hf
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun z => ?_⟩
  obtain ⟨w, m, n, h0, h1, h2, h3, hz⟩ := exists_reduce z
  have hw : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
  have hb : ‖thetaQuot ((w.re : ℂ) + (w.im : ℂ) * Complex.I)‖ ≤ M :=
    hM (w.re, w.im) (Set.mk_mem_prod ⟨h0, h1⟩ ⟨h2, h3⟩)
  rw [hw] at hb
  rw [hz, thetaQuot_add_int_add_int_mul_I]
  exact hb

theorem isBounded_range_thetaQuot : Bornology.IsBounded (Set.range thetaQuot) := by
  obtain ⟨M, hM⟩ := exists_bound_thetaQuot
  have hM' : ∀ x ∈ Set.range thetaQuot, ‖x‖ ≤ M := by
    rintro _ ⟨z, rfl⟩
    exact hM z
  first
    | exact isBounded_iff_forall_norm_le.mpr ⟨M, hM'⟩
    | exact (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr
        ⟨M, fun x hx => by
          rw [mem_closedBall_zero_iff]
          exact hM' x hx⟩

/-- The constant value `c` of `θ / P` (`c = ∏_{m ≥ 1} (1 − ρ^{2m})`, not needed here). -/
def thetaConst : ℂ := thetaQuot 0

/-- **K2f.** `θ / P` is constant, by Liouville. -/
theorem thetaQuot_eq_thetaConst (z : ℂ) : thetaQuot z = thetaConst := by
  first
    | exact differentiable_thetaQuot.apply_eq_apply_of_bounded isBounded_range_thetaQuot z 0
    | (obtain ⟨c, hc⟩ := differentiable_thetaQuot.exists_const_forall_eq_of_bounded
         isBounded_range_thetaQuot
       show thetaQuot z = thetaQuot 0
       rw [hc z, hc 0])

/-- **K2f.** `θ z = c · P z` for every `z`. -/
theorem thetaI_eq_mul_thetaProd (z : ℂ) : thetaI z = thetaConst * thetaProd z := by
  rw [thetaI_eq_thetaQuot_mul_thetaProd z, thetaQuot_eq_thetaConst z]

/-- **K2f.** `c ≠ 0`: otherwise `θ = 0` and `θ′ (z₀) = 0`, against `thetaI'_zakZeroPt_ne_zero`. -/
theorem thetaConst_ne_zero : thetaConst ≠ 0 := by
  intro h
  have hfun : thetaI = fun _ : ℂ => (0 : ℂ) := by
    funext z
    rw [thetaI_eq_mul_thetaProd z, h, zero_mul]
  have h1 : HasDerivAt thetaI (jacobiTheta₂' zakZeroPt Complex.I) zakZeroPt :=
    hasDerivAt_thetaI zakZeroPt
  rw [hfun] at h1
  exact thetaI'_zakZeroPt_ne_zero (h1.unique (hasDerivAt_const zakZeroPt (0 : ℂ)))

/-- **K2f (K2).** The zeros of `θ` are exactly the points `z₀ + m + n i`, `m n : ℤ`. -/
theorem thetaI_eq_zero_iff (z : ℂ) :
    thetaI z = 0 ↔ ∃ m n : ℤ, z = zakZeroPt + m + n * Complex.I := by
  constructor
  · intro h
    apply (thetaProd_eq_zero_iff z).mp
    rw [thetaI_eq_mul_thetaProd z] at h
    exact (mul_eq_zero.mp h).resolve_left thetaConst_ne_zero
  · intro h
    exact thetaI_eq_zero_of_thetaProd_eq_zero z ((thetaProd_eq_zero_iff z).mpr h)

/-- The same statement for Mathlib's `jacobiTheta₂ z i` (`thetaI z = jacobiTheta₂ z i`). -/
theorem jacobiTheta₂_I_eq_zero_iff (z : ℂ) :
    jacobiTheta₂ z Complex.I = 0 ↔ ∃ m n : ℤ, z = zakZeroPt + m + n * Complex.I :=
  thetaI_eq_zero_iff z

end BLT

end

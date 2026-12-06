module

public import BLTAudit.ThetaProductSimpleZero
public import BLTAudit.ThetaQuasiPeriod

@[expose] public section

/-!
# K2e. The quotient `θ / P` is entire and doubly periodic

With `θ = thetaI` (H6, K1), `P = thetaProd` (K2c), `z₀ = zakZeroPt`, this file defines

  `thetaQuot z = if P z = 0 then θ′ z / P′ z else θ z / P z`

(through the general `slopeQuot f g`, `f / g` with `f′ / g′` where `g` vanishes) and proves:

* `differentiableAt_slopeQuot_of_ne` and `differentiableAt_slopeQuot_of_simple_zero`: for entire `f`,
  `g`, `slopeQuot f g` is differentiable where `g ≠ 0`, and at a zero `a` of `g` with `f a = 0` and
  `g′ a ≠ 0` (there `slopeQuot f g = dslope f a / dslope g a` on a neighbourhood, by
  `sub_smul_dslope`, and `Complex.differentiableOn_dslope`, as in H15);
* `thetaI_eq_zero_of_thetaProd_eq_zero`: `P z = 0 → θ z = 0` (`thetaI_zakZeroPt` of H6,
  `thetaI_add_int_eq_zero_iff` of K1, `thetaProd_eq_zero_iff` of K2c);
* `differentiable_thetaQuot`, `continuous_thetaQuot`: `thetaQuot` is entire (`deriv_thetaProd_ne_zero`
  of K2d at the zeros of `P`);
* `thetaQuot_add_one`, `thetaQuot_add_I`: `thetaQuot (z + 1) = thetaQuot z` and
  `thetaQuot (z + i) = thetaQuot z` (`θ` and `P` have the same multipliers, K1 and K2c; at a zero the
  derivatives do too, `deriv_thetaI_add_I` of K1 and `deriv_thetaProd_add_I_of_zero` of K2d);
* `thetaQuot_add_int`, `thetaQuot_add_int_mul_I`, `thetaQuot_add_int_add_int_mul_I`: the shifts by
  `m`, `n i` and `m + n i`, `m n : ℤ` (induction with `Int.induction_on`);
* `thetaI_eq_thetaQuot_mul_thetaProd`: `θ z = thetaQuot z * P z` for all `z`.

What this file does NOT prove: that `thetaQuot` is bounded or constant (Liouville), the relation
`θ = c · P` with a constant `c`, `c ≠ 0`, and the zeros of `θ` (K2f, K2), nor [HZ] (K3). Hence it
proves nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open scoped Classical in
/-- `f z / g z`, and `f′ z / g′ z` where `g z = 0` (the removable singularity of a quotient with a
simple zero). -/
def slopeQuot (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if g z = 0 then deriv f z / deriv g z else f z / g z

theorem slopeQuot_of_ne {f g : ℂ → ℂ} {z : ℂ} (h : g z ≠ 0) : slopeQuot f g z = f z / g z := by
  first
    | (unfold slopeQuot
       rw [if_neg h])
    | simp [slopeQuot, h]

theorem slopeQuot_of_eq {f g : ℂ → ℂ} {z : ℂ} (h : g z = 0) :
    slopeQuot f g z = deriv f z / deriv g z := by
  first
    | (unfold slopeQuot
       rw [if_pos h])
    | simp [slopeQuot, h]

/-- Where `g ≠ 0`, `slopeQuot f g` is the ordinary quotient of differentiable functions. -/
theorem differentiableAt_slopeQuot_of_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {z : ℂ} (hz : g z ≠ 0) :
    DifferentiableAt ℂ (slopeQuot f g) z := by
  have hev : ∀ᶠ w in nhds z, g w ≠ 0 := by
    first
      | exact hg.continuous.continuousAt.eventually_ne hz
      | exact Filter.Tendsto.eventually_ne hg.continuous.continuousAt hz
  have hq : slopeQuot f g =ᶠ[nhds z] fun w : ℂ => f w / g w := by
    filter_upwards [hev] with w hw
    exact slopeQuot_of_ne hw
  exact ((hf z).div (hg z) hz).congr_of_eventuallyEq hq

theorem differentiableAt_dslope_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    DifferentiableAt ℂ (dslope f a) a := by
  have hu : (Set.univ : Set ℂ) ∈ nhds a := Filter.univ_mem
  have hd : DifferentiableOn ℂ f Set.univ := hf.differentiableOn
  exact ((Complex.differentiableOn_dslope hu).mpr hd).differentiableAt hu

/-- `f w = (w − a) · dslope f a w` when `f a = 0`. -/
theorem eq_sub_mul_dslope_of_eq_zero (f : ℂ → ℂ) {a : ℂ} (ha : f a = 0) (w : ℂ) :
    f w = (w - a) * dslope f a w := by
  have h := sub_smul_dslope f a w
  rw [ha, sub_zero, smul_eq_mul] at h
  exact h.symm

/-- At a simple zero `a` of `g` where `f a = 0`, `slopeQuot f g` is differentiable: near `a` it is
`dslope f a / dslope g a`, with `dslope g a a = g′ a ≠ 0`. -/
theorem differentiableAt_slopeQuot_of_simple_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {a : ℂ} (hfa : f a = 0) (hga : g a = 0) (hg' : deriv g a ≠ 0) :
    DifferentiableAt ℂ (slopeQuot f g) a := by
  have hdf := differentiableAt_dslope_of_entire hf a
  have hdg := differentiableAt_dslope_of_entire hg a
  have hD : dslope g a a ≠ 0 := by
    rw [dslope_same]
    exact hg'
  have hev : ∀ᶠ w in nhds a, dslope g a w ≠ 0 := by
    first
      | exact hdg.continuousAt.eventually_ne hD
      | exact Filter.Tendsto.eventually_ne hdg.continuousAt hD
  have hq : slopeQuot f g =ᶠ[nhds a] fun w : ℂ => dslope f a w / dslope g a w := by
    filter_upwards [hev] with w hw
    by_cases hwa : w = a
    · rw [hwa, slopeQuot_of_eq hga]
      simp only [dslope_same]
    · have hgw : g w = (w - a) * dslope g a w := eq_sub_mul_dslope_of_eq_zero g hga w
      have hfw : f w = (w - a) * dslope f a w := eq_sub_mul_dslope_of_eq_zero f hfa w
      have hwa' : w - a ≠ 0 := sub_ne_zero.mpr hwa
      have hg0 : g w ≠ 0 := by
        rw [hgw]
        exact mul_ne_zero hwa' hw
      rw [slopeQuot_of_ne hg0, hgw, hfw]
      exact mul_div_mul_left _ _ hwa'
  exact (hdf.div hdg hD).congr_of_eventuallyEq hq

/-- **K2e.** `θ / P`, with `θ′ / P′` at the zeros of `P`. -/
def thetaQuot : ℂ → ℂ := slopeQuot thetaI thetaProd

theorem thetaQuot_of_ne {z : ℂ} (h : thetaProd z ≠ 0) : thetaQuot z = thetaI z / thetaProd z :=
  slopeQuot_of_ne h

theorem thetaQuot_of_eq {z : ℂ} (h : thetaProd z = 0) :
    thetaQuot z = deriv thetaI z / deriv thetaProd z :=
  slopeQuot_of_eq h

/-- **K2e.** `θ` vanishes at every zero of `P` (the zeros `z₀ + m + n i` of K2c are zeros of `θ` by
K1 and H6). -/
theorem thetaI_eq_zero_of_thetaProd_eq_zero (z : ℂ) (h : thetaProd z = 0) : thetaI z = 0 := by
  obtain ⟨m, n, hz⟩ := (thetaProd_eq_zero_iff z).mp h
  rw [hz]
  exact (thetaI_add_int_eq_zero_iff zakZeroPt m n).mpr thetaI_zakZeroPt

/-- **K2e.** `θ / P` is entire. -/
theorem differentiable_thetaQuot : Differentiable ℂ thetaQuot := by
  show Differentiable ℂ (slopeQuot thetaI thetaProd)
  intro z
  by_cases hz : thetaProd z = 0
  · exact differentiableAt_slopeQuot_of_simple_zero differentiable_thetaI differentiable_thetaProd
      (thetaI_eq_zero_of_thetaProd_eq_zero z hz) hz (deriv_thetaProd_ne_zero z hz)
  · exact differentiableAt_slopeQuot_of_ne differentiable_thetaI differentiable_thetaProd hz

theorem continuous_thetaQuot : Continuous thetaQuot :=
  differentiable_thetaQuot.continuous

/-- **K2e.** `θ / P` is `1`-periodic. -/
theorem thetaQuot_add_one (z : ℂ) : thetaQuot (z + 1) = thetaQuot z := by
  have hP : thetaProd (z + 1) = thetaProd z := thetaProd_add_one z
  have hdP : deriv thetaProd (z + 1) = deriv thetaProd z := by
    have h := deriv_thetaProd_add_int 1 z
    first
      | (rw [Int.cast_one] at h
         exact h)
      | simpa using h
  by_cases hz : thetaProd z = 0
  · have hz1 : thetaProd (z + 1) = 0 := by
      rw [hP]
      exact hz
    rw [thetaQuot_of_eq hz1, thetaQuot_of_eq hz, deriv_thetaI_add_one, hdP]
  · have hz1 : thetaProd (z + 1) ≠ 0 := by
      rw [hP]
      exact hz
    rw [thetaQuot_of_ne hz1, thetaQuot_of_ne hz, thetaI_add_one, hP]

/-- **K2e.** `θ / P` is `i`-periodic: the multiplier `exp (π − 2π i z)` of `θ` and of `P` cancels,
and so does the one of the derivatives at a zero of `P` (where `θ z = 0`). -/
theorem thetaQuot_add_I (z : ℂ) : thetaQuot (z + Complex.I) = thetaQuot z := by
  have hE : Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) ≠ 0 :=
    Complex.exp_ne_zero _
  by_cases hz : thetaProd z = 0
  · have hz1 : thetaProd (z + Complex.I) = 0 := by
      rw [thetaProd_add_I, hz, mul_zero]
    have hθ : thetaI z = 0 := thetaI_eq_zero_of_thetaProd_eq_zero z hz
    rw [thetaQuot_of_eq hz1, thetaQuot_of_eq hz, deriv_thetaI_add_I,
      deriv_thetaProd_add_I_of_zero z hz, hθ, mul_zero, sub_zero]
    exact mul_div_mul_left _ _ hE
  · have hz1 : thetaProd (z + Complex.I) ≠ 0 := by
      rw [thetaProd_add_I]
      exact mul_ne_zero hE hz
    rw [thetaQuot_of_ne hz1, thetaQuot_of_ne hz, thetaI_add_I, thetaProd_add_I]
    exact mul_div_mul_left _ _ hE

/-- A function with `F (w + c) = F w` for all `w` also has `F (z + n c) = F z` for `n : ℤ`. -/
theorem add_int_mul_eq_of_add_eq {F : ℂ → ℂ} {c : ℂ} (h : ∀ w, F (w + c) = F w) (z : ℂ)
    (n : ℤ) : F (z + (n : ℂ) * c) = F z := by
  refine Int.induction_on n ?_ ?_ ?_
  · have e : z + ((0 : ℤ) : ℂ) * c = z := by
      rw [Int.cast_zero]
      ring
    show F (z + ((0 : ℤ) : ℂ) * c) = F z
    rw [e]
  · intro i ih
    have e : z + ((((i : ℤ) + 1 : ℤ)) : ℂ) * c = (z + ((i : ℤ) : ℂ) * c) + c := by
      first
        | (push_cast
           ring1)
        | (simp only [Int.cast_add, Int.cast_one]
           ring1)
    have ih' : F (z + ((i : ℤ) : ℂ) * c) = F z := ih
    show F (z + ((((i : ℤ) + 1 : ℤ)) : ℂ) * c) = F z
    rw [e, h, ih']
  · intro i ih
    have e : z + ((-(i : ℤ) : ℤ) : ℂ) * c = (z + ((-(i : ℤ) - 1 : ℤ) : ℂ) * c) + c := by
      first
        | (push_cast
           ring1)
        | (simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
           ring1)
    have ih' : F (z + ((-(i : ℤ) : ℤ) : ℂ) * c) = F z := ih
    rw [e, h] at ih'
    show F (z + ((-(i : ℤ) - 1 : ℤ) : ℂ) * c) = F z
    exact ih'

/-- `thetaQuot (z + m) = thetaQuot z` for `m : ℤ`. -/
theorem thetaQuot_add_int (z : ℂ) (m : ℤ) : thetaQuot (z + m) = thetaQuot z := by
  have h := add_int_mul_eq_of_add_eq (F := thetaQuot) (c := 1) thetaQuot_add_one z m
  first
    | (rw [mul_one] at h
       exact h)
    | simpa using h

/-- `thetaQuot (z + n i) = thetaQuot z` for `n : ℤ`. -/
theorem thetaQuot_add_int_mul_I (z : ℂ) (n : ℤ) : thetaQuot (z + n * Complex.I) = thetaQuot z :=
  add_int_mul_eq_of_add_eq (F := thetaQuot) (c := Complex.I) thetaQuot_add_I z n

/-- `thetaQuot (z + m + n i) = thetaQuot z` for `m n : ℤ`. -/
theorem thetaQuot_add_int_add_int_mul_I (z : ℂ) (m n : ℤ) :
    thetaQuot (z + m + n * Complex.I) = thetaQuot z := by
  rw [thetaQuot_add_int_mul_I (z + m) n, thetaQuot_add_int z m]

/-- **K2e.** `θ z = thetaQuot z * P z` for every `z`. -/
theorem thetaI_eq_thetaQuot_mul_thetaProd (z : ℂ) : thetaI z = thetaQuot z * thetaProd z := by
  by_cases hz : thetaProd z = 0
  · rw [hz, mul_zero]
    exact thetaI_eq_zero_of_thetaProd_eq_zero z hz
  · rw [thetaQuot_of_ne hz]
    first
      | exact (div_mul_cancel₀ _ hz).symm
      | rw [div_mul_eq_mul_div, mul_div_assoc, div_self hz, mul_one]
      | (field_simp
         done)

end BLT

end

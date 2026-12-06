module

public import BLTAudit.Basic
public import BLTAudit.GStandardForm

@[expose] public section

/-!
# L4b. The interpolation identities (A1)

On a cell `[x_j, x_j + h]`, written with the local variable `s ∈ [0, h]`, the piecewise linear interpolant is
`cellI h a b s = (1 − s/h) a + (s/h) b` (with `a = b j`, `b = b (j + 1)`) and the step function is the constant `a`.
For `h > 0` and `a b : ℂ` this file proves, as interval integrals over `s ∈ [0, h]`:

* `integral_cellJ`: `∫ ‖a‖² = h ‖a‖²`;
* `hasDerivAt_cellI`: `cellI h a b` has derivative `h⁻¹ (b − a)` at every `s`, and `integral_cellI_deriv`:
  `∫ ‖h⁻¹ (b − a)‖² = h⁻¹ ‖b − a‖²`;
* `integral_cellI`: `∫ ‖cellI h a b s‖² = h (‖a‖² + ‖b‖² + Re (a · conj b)) / 3`, and in the form used for the sum,
  `integral_cellI'`: `= h (‖a‖² + ‖b‖²)/2 − (h/6) ‖b − a‖²`;
* `integral_cellI_sub`: `∫ ‖cellI h a b s − a‖² = (h/3) ‖b − a‖²`.

Summed over `j : ZMod N` (the last cell joins across the seam `j + 1 = 0`), with
`K = h ∑_j h⁻² ‖b (j + 1) − b j‖²`:

* `sum_integral_cellJ`: `∑_j ∫ ‖b j‖² = h ∑_j ‖b j‖²` (the paper's `‖J_d b‖² = ‖b‖_d²`);
* `sum_integral_cellI_deriv`: `∑_j ∫ ‖(I b)′‖² = K`;
* `sum_integral_cellI`: `∑_j ∫ ‖I b‖² = h ∑_j ‖b j‖² − (h²/6) K`;
* `sum_integral_cellI_sub`: `∑_j ∫ ‖I b − J b‖² = (h²/3) K`.

Convention: `J b = b j` on the whole cell `[x_j, x_j + h)` (left endpoint), so the last identity has the constant `h²/3`.
The paper writes `h²/12`, which is the value for the centred (Voronoi) cells it uses for `J_d`; with that convention the
identity is not what is proved here. The identities hold for every `h > 0`, in particular `h = 1/d`.

What this file does NOT prove: the step functions as functions on `ℝ` or the circle (only the per-cell integrals in
the local variable), compactness or lower semicontinuity (L4g), anything about eigenvalues (L4c–L4h); nothing toward
[HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Finset

/-- The linear interpolant on one cell, in the local variable `s ∈ [0, h]`. -/
def cellI (h : ℝ) (a b : ℂ) (s : ℝ) : ℂ := ((1 - s / h : ℝ) : ℂ) * a + ((s / h : ℝ) : ℂ) * b

/-- `∫₀^h (α + β s + γ s²) ds = α h + β h²/2 + γ h³/3`. -/
theorem integral_quad (α β γ h : ℝ) :
    ∫ s in (0 : ℝ)..h, (α + β * s + γ * s ^ 2) = α * h + β * h ^ 2 / 2 + γ * h ^ 3 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun x : ℝ => α * x + β / 2 * x ^ 2 + γ / 3 * x ^ 3) (α + β * x + γ * x ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).const_mul α).add ((hasDerivAt_pow 2 x).const_mul (β / 2))
    have h2 := h1.add ((hasDerivAt_pow 3 x).const_mul (γ / 3))
    exact h2.congr_deriv (by norm_num <;> ring)
  have hint : IntervalIntegrable (fun x : ℝ => α + β * x + γ * x ^ 2) MeasureTheory.volume 0 h :=
    (by fun_prop : Continuous fun x : ℝ => α + β * x + γ * x ^ 2).intervalIntegrable 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  first
    | (beta_reduce; ring)
    | (norm_num; ring)
    | norm_num
    | (simp; ring)

/-- The step function on one cell: `∫₀^h ‖a‖² = h ‖a‖²`. -/
theorem integral_cellJ (h : ℝ) (a : ℂ) : ∫ _s in (0 : ℝ)..h, ‖a‖ ^ 2 = h * ‖a‖ ^ 2 := by
  first
    | (rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
    | simp

/-- The derivative of the interpolant on a cell is `h⁻¹ (b − a)`. -/
theorem hasDerivAt_cellI (h : ℝ) (a b : ℂ) (s : ℝ) :
    HasDerivAt (cellI h a b) (((h⁻¹ : ℝ) : ℂ) * (b - a)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s / h) (1 / h) s := (hasDerivAt_id' s).div_const h
  have h2 : HasDerivAt (fun s : ℝ => 1 - s / h) (-(1 / h)) s := h1.const_sub 1
  have h3 := (h2.ofReal_comp.mul_const a).add (h1.ofReal_comp.mul_const b)
  exact h3.congr_deriv (by push_cast; ring)

/-- `∫₀^h ‖h⁻¹ (b − a)‖² = h⁻¹ ‖b − a‖²` for `h > 0`. -/
theorem integral_cellI_deriv {h : ℝ} (hh : 0 < h) (a b : ℂ) :
    ∫ _s in (0 : ℝ)..h, ‖((h⁻¹ : ℝ) : ℂ) * (b - a)‖ ^ 2 = h⁻¹ * ‖b - a‖ ^ 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  first
    | (field_simp; ring)
    | field_simp
    | ring

/-- `∫₀^h ‖cellI h a b s‖² = h (‖a‖² + ‖b‖² + Re (a · conj b)) / 3` for `h > 0`. -/
theorem integral_cellI {h : ℝ} (hh : 0 < h) (a b : ℂ) :
    ∫ s in (0 : ℝ)..h, ‖cellI h a b s‖ ^ 2
      = h * (‖a‖ ^ 2 + ‖b‖ ^ 2 + (a * (starRingEnd ℂ) b).re) / 3 := by
  have hh0 : h ≠ 0 := hh.ne'
  have hpt : ∀ s : ℝ, ‖cellI h a b s‖ ^ 2
      = (a.re ^ 2 + a.im ^ 2) + (2 * (a.re * (b.re - a.re) + a.im * (b.im - a.im)) / h) * s
        + (((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) / h ^ 2) * s ^ 2 := by
    intro s
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [cellI, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    first
      | (field_simp; ring)
      | field_simp
      | ring
  simp_rw [hpt]
  rw [integral_quad]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  first
    | (field_simp; ring)
    | field_simp
    | ring

/-- The same integral in the form used for the sum over cells. -/
theorem integral_cellI' {h : ℝ} (hh : 0 < h) (a b : ℂ) :
    ∫ s in (0 : ℝ)..h, ‖cellI h a b s‖ ^ 2
      = h * ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) - h / 6 * ‖b - a‖ ^ 2 := by
  rw [integral_cellI hh]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `∫₀^h ‖cellI h a b s − a‖² = (h/3) ‖b − a‖²` for `h > 0` (left-endpoint step function). -/
theorem integral_cellI_sub {h : ℝ} (hh : 0 < h) (a b : ℂ) :
    ∫ s in (0 : ℝ)..h, ‖cellI h a b s - a‖ ^ 2 = h / 3 * ‖b - a‖ ^ 2 := by
  have hh0 : h ≠ 0 := hh.ne'
  have hpt : ∀ s : ℝ, ‖cellI h a b s - a‖ ^ 2
      = 0 + 0 * s + (((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) / h ^ 2) * s ^ 2 := by
    intro s
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [cellI, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    first
      | (field_simp; ring)
      | field_simp
      | ring
  simp_rw [hpt]
  rw [integral_quad]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  first
    | (field_simp; ring)
    | field_simp
    | ring

variable {N : ℕ} [NeZero N]

/-- `‖J b‖² = ‖b‖²_d`: `∑_j ∫₀^h ‖b j‖² = h ∑_j ‖b j‖²`. -/
theorem sum_integral_cellJ (h : ℝ) (b : ZMod N → ℂ) :
    ∑ j, ∫ _s in (0 : ℝ)..h, ‖b j‖ ^ 2 = h * ∑ j, ‖b j‖ ^ 2 := by
  simp_rw [integral_cellJ]
  rw [Finset.mul_sum]

/-- `∫ |(I b)′|² = K`: `∑_j ∫₀^h ‖h⁻¹ (b (j+1) − b j)‖² = h ∑_j h⁻² ‖b (j+1) − b j‖²`. -/
theorem sum_integral_cellI_deriv {h : ℝ} (hh : 0 < h) (b : ZMod N → ℂ) :
    ∑ j, ∫ _s in (0 : ℝ)..h, ‖((h⁻¹ : ℝ) : ℂ) * (b (j + 1) - b j)‖ ^ 2
      = h * ∑ j, h⁻¹ ^ 2 * ‖b (j + 1) - b j‖ ^ 2 := by
  have hh0 : h ≠ 0 := hh.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_cellI_deriv hh]
  first
    | (field_simp; ring)
    | field_simp
    | ring

/-- `‖I b‖² = ‖b‖²_d − (h²/6) K`. -/
theorem sum_integral_cellI {h : ℝ} (hh : 0 < h) (b : ZMod N → ℂ) :
    ∑ j, ∫ s in (0 : ℝ)..h, ‖cellI h (b j) (b (j + 1)) s‖ ^ 2
      = h * ∑ j, ‖b j‖ ^ 2 - h ^ 2 / 6 * (h * ∑ j, h⁻¹ ^ 2 * ‖b (j + 1) - b j‖ ^ 2) := by
  have hh0 : h ≠ 0 := hh.ne'
  have hshift : ∑ j : ZMod N, ‖b (j + 1)‖ ^ 2 = ∑ j : ZMod N, ‖b j‖ ^ 2 :=
    sum_zmod_add_one (fun j => ‖b j‖ ^ 2)
  have e1 : ∑ j : ZMod N, h * ((‖b j‖ ^ 2 + ‖b (j + 1)‖ ^ 2) / 2) = h * ∑ j, ‖b j‖ ^ 2 := by
    have e : ∑ j : ZMod N, h * ((‖b j‖ ^ 2 + ‖b (j + 1)‖ ^ 2) / 2)
        = h / 2 * (∑ j : ZMod N, ‖b j‖ ^ 2 + ∑ j : ZMod N, ‖b (j + 1)‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [e, hshift]
    ring
  have e2 : ∑ j : ZMod N, h / 6 * ‖b (j + 1) - b j‖ ^ 2
      = h ^ 2 / 6 * (h * ∑ j, h⁻¹ ^ 2 * ‖b (j + 1) - b j‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    first
      | (field_simp; ring)
      | field_simp
      | ring
  simp_rw [integral_cellI' hh]
  rw [Finset.sum_sub_distrib, e1, e2]

/-- `‖I b − J b‖² = (h²/3) K` (left-endpoint step function; the paper's `h²/12` is for centred cells). -/
theorem sum_integral_cellI_sub {h : ℝ} (hh : 0 < h) (b : ZMod N → ℂ) :
    ∑ j, ∫ s in (0 : ℝ)..h, ‖cellI h (b j) (b (j + 1)) s - b j‖ ^ 2
      = h ^ 2 / 3 * (h * ∑ j, h⁻¹ ^ 2 * ‖b (j + 1) - b j‖ ^ 2) := by
  have hh0 : h ≠ 0 := hh.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_cellI_sub hh]
  first
    | (field_simp; ring)
    | field_simp
    | ring

end BLT

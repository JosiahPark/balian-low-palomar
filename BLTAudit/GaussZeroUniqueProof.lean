module

public import BLTAudit.ThetaZeros
public import BLTAudit.GaussZeroTheta
public import BLTAudit.ZakZero

@[expose] public section

/-!
# K3. [HZ] as a theorem: `GaussZeroUnique`

With `F = gaussZak` (`BLTAudit/Basic.lean`), `θ z = jacobiTheta₂ z i` (`thetaI`, H6), `z₀ = zakZeroPt`
`= 1/2 − i/2`, and `thetaI_eq_zero_iff` of K2f (`θ z = 0 ↔ ∃ m n : ℤ, z = z₀ + m + n i`), this file
proves:

* `zakZeroPt_re_half`, `zakZeroPt_im_half`: `re z₀ = 1/2`, `im z₀ = −1/2`;
* `exists_int_of_gaussZak_eq_zero`: if `F (x, y) = 0` for real `x y` (no range condition), then
  `y = 1/2 + m` and `x = 1/2 − n` for some `m n : ℤ`; these are the real and imaginary parts of
  `y − x i = z₀ + m + n i`, and `gaussZak_eq_zero_iff` of H8 passes from `F` to `θ`;
* `gaussZeroUnique : GaussZeroUnique` ([HZ]): for `0 ≤ x, y < 1` the range gives `−1 < m < 1` and
  `−1 < n < 1`, so `m = n = 0` and `(x, y) = (1/2, 1/2)`;
* `gaussZak_eq_zero_iff_half`: for `0 ≤ x, y < 1`, `F (x, y) = 0 ↔ x = 1/2 ∧ y = 1/2` (the converse is
  `gaussZak_half_half` of C3);
* `jacobiTheta₂_ne_zero_of_mem_square`: `jacobiTheta₂ (y − x i) i ≠ 0` for `0 ≤ x, y < 1` with
  `(x, y) ≠ (1/2, 1/2)`, the right-hand side of `gaussZeroUnique_iff_theta` of H8.

So [HZ] is now a theorem and no longer a hypothesis; it uses the zero set of `θ` from K2 (the product
`thetaProd`, the quotient `thetaQuot`, Liouville), and no estimate of `jacobiTheta`.

What this file does NOT prove: it does not remove the hypothesis `GaussZeroUnique` from the earlier
statements (H3, H14, H17, J4); that is K4. It proves nothing toward [HA], [HLζ], [HU], [HL],
Theorem 4.1 or Theorem 1.1, which are not proved.
-/

noncomputable section

namespace BLT

/-- The real part of `z₀ = 1/2 − i/2` (same statement as `zakZeroPt_re` of the grid-square file,
proved here so as not to import it). -/
theorem zakZeroPt_re_half : zakZeroPt.re = 1 / 2 := by
  first
    | (simp only [zakZeroPt, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring)
    | simp [zakZeroPt]

/-- The imaginary part of `z₀ = 1/2 − i/2`. -/
theorem zakZeroPt_im_half : zakZeroPt.im = -(1 / 2) := by
  first
    | (simp only [zakZeroPt, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring)
    | simp [zakZeroPt]

/-- **K3.** Every zero `(x, y)` of the Gaussian Zak transform has `y = 1/2 + m`, `x = 1/2 − n`
with `m n : ℤ`: the real and imaginary parts of `y − x i = z₀ + m + n i`. -/
theorem exists_int_of_gaussZak_eq_zero (x y : ℝ) (hF : gaussZak x y = 0) :
    ∃ m n : ℤ, y = 1 / 2 + (m : ℝ) ∧ x = 1 / 2 - (n : ℝ) := by
  obtain ⟨m, n, h⟩ := (thetaI_eq_zero_iff _).mp ((gaussZak_eq_zero_iff x y).mp hF)
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  refine ⟨m, n, ?_, ?_⟩
  · first
      | (simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          zakZeroPt_re_half] at h1; linarith)
      | (simp [zakZeroPt_re_half] at h1; linarith)
  · first
      | (simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          zakZeroPt_im_half] at h2; linarith)
      | (simp [zakZeroPt_im_half] at h2; linarith)

/-- **K3 ([HZ]).** In the half-open unit square the only zero of `F = gaussZak` is `(1/2, 1/2)`. -/
theorem gaussZeroUnique : GaussZeroUnique := by
  intro x y hx0 hx1 hy0 hy1 hF
  obtain ⟨m, n, hy, hx⟩ := exists_int_of_gaussZak_eq_zero x y hF
  have hm1 : (-1 : ℤ) < m := by
    have h : (-1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast h
  have hm2 : m < 1 := by
    have h : (m : ℝ) < 1 := by linarith
    exact_mod_cast h
  have hn1 : (-1 : ℤ) < n := by
    have h : (-1 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h
  have hn2 : n < 1 := by
    have h : (n : ℝ) < 1 := by linarith
    exact_mod_cast h
  have hm : m = 0 := by omega
  have hn : n = 0 := by omega
  have hm' : (m : ℝ) = 0 := by exact_mod_cast hm
  have hn' : (n : ℝ) = 0 := by exact_mod_cast hn
  exact ⟨by linarith, by linarith⟩

/-- **K3.** For `0 ≤ x, y < 1`: `F (x, y) = 0` iff `(x, y) = (1/2, 1/2)`. -/
theorem gaussZak_eq_zero_iff_half (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hy1 : y < 1) : gaussZak x y = 0 ↔ x = 1 / 2 ∧ y = 1 / 2 := by
  constructor
  · intro hF
    exact gaussZeroUnique x y hx0 hx1 hy0 hy1 hF
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    exact gaussZak_half_half

/-- **K3.** `jacobiTheta₂ (y − x i) i ≠ 0` on the half-open square minus its centre. -/
theorem jacobiTheta₂_ne_zero_of_mem_square (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hy1 : y < 1) (hne : ¬ (x = 1 / 2 ∧ y = 1 / 2)) :
    jacobiTheta₂ ((y : ℂ) - (x : ℂ) * Complex.I) Complex.I ≠ 0 :=
  gaussZeroUnique_iff_theta.mp gaussZeroUnique x y hx0 hx1 hy0 hy1 hne

end BLT

end

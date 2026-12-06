module

public import BLTAudit.PhasePerturbation

@[expose] public section

/-!
# H16dd. (U8) and (U9) for the model phase at one site

`ph w = w / |w|` is the phase map of H1, and the model vortex phase of (U6), with the zero moved to
`0`, is `V(z) = ph z`.

Proved here:

* `sq_norm_ph_one_add_sub_one`: for `‖w‖ ≤ 1/4`, `|‖ph (1 + w) − 1‖² − (Im w)²| ≤ 4 ‖w‖³`;
* `vortex_edge_pair`: for `0 < h` and `4 h ≤ ‖z‖`,
  `|‖ph (z − h) − ph z‖² + ‖ph (z − h i) − ph z‖² − h² / ‖z‖²| ≤ 8 h³ / ‖z‖³`.

In `vortex_edge_pair`, `z` stands for a grid point minus the zero `z₀`, and `z − h`, `z − h i` for
its two forward neighbours. The first statement, applied to `w = −h/z` and to `w i`, is (U8) for
the two edges (`h |∂_j V|` is `|Im (η/z)|` for the edge `η`), and `(Im w)² + (Re w)² = h² / ‖z‖²`
is (U9).

Steps: `ph_mul_norm`, `norm_ph_sub_one_mul`, `sq_norm_sub_ofReal_norm` (so that
`‖ph u − 1‖² ‖u‖² = 2 ‖u‖² − 2 ‖u‖ Re u`), `norm_ph_mul_one_add_sub`, and the real arithmetic
`abs_sub_le_of_mul_eq`, `abs_sub_sq_le_of_ph`: with `n = ‖1 + w‖`, `a = Re w`, `b = Im w` and
`X = ‖ph (1 + w) − 1‖²`, `X · n (n + 1 + a) = 2 b²`, `n (n + 1 + a) ≥ 9/8` and
`|2 − n (n + 1 + a)| ≤ (9/2) ‖w‖`.

What this file does NOT prove: that the neighbours of a grid point are `z − h` and `z − h i`
(H16df), any sum over sites, the magnetic factor or the gauge of `zakExt` (H16dg), the comparison
of the Gaussian phase with `V` in (U7). Nothing here proves (3.3), [HV], [HV₂], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- `ph u · ‖u‖ = u` for `u ≠ 0`. -/
theorem ph_mul_norm {u : ℂ} (hu : u ≠ 0) : ph u * ((‖u‖ : ℝ) : ℂ) = u := by
  have hnC : ((‖u‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hu).ne'
  unfold ph
  first
    | exact div_mul_cancel₀ u hnC
    | exact ((div_eq_iff hnC).mp rfl).symm

/-- `‖ph u − 1‖ · ‖u‖ = ‖u − ‖u‖‖` for `u ≠ 0`. -/
theorem norm_ph_sub_one_mul {u : ℂ} (hu : u ≠ 0) :
    ‖ph u - 1‖ * ‖u‖ = ‖u - ((‖u‖ : ℝ) : ℂ)‖ := by
  have h1 : (ph u - 1) * ((‖u‖ : ℝ) : ℂ) = u - ((‖u‖ : ℝ) : ℂ) := by
    rw [sub_mul, one_mul, ph_mul_norm hu]
  have h2 : ‖((‖u‖ : ℝ) : ℂ)‖ = ‖u‖ := Complex.norm_of_nonneg (norm_nonneg u)
  calc ‖ph u - 1‖ * ‖u‖ = ‖ph u - 1‖ * ‖((‖u‖ : ℝ) : ℂ)‖ := by rw [h2]
    _ = ‖(ph u - 1) * ((‖u‖ : ℝ) : ℂ)‖ := (norm_mul _ _).symm
    _ = ‖u - ((‖u‖ : ℝ) : ℂ)‖ := by rw [h1]

/-- `‖u − ‖u‖‖² = 2 ‖u‖² − 2 ‖u‖ Re u`. -/
theorem sq_norm_sub_ofReal_norm (u : ℂ) :
    ‖u - ((‖u‖ : ℝ) : ℂ)‖ ^ 2 = 2 * ‖u‖ ^ 2 - 2 * ‖u‖ * u.re := by
  have h3 : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm u, Complex.normSq_apply]
  rw [Complex.sq_norm (u - ((‖u‖ : ℝ) : ℂ)), Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination h3

/-- `‖ph (z (1 + w)) − ph z‖ = ‖ph (1 + w) − 1‖` for `z ≠ 0`. -/
theorem norm_ph_mul_one_add_sub {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖ph (z * (1 + w)) - ph z‖ = ‖ph (1 + w) - 1‖ := by
  have e : ph (z * (1 + w)) - ph z = ph z * (ph (1 + w) - 1) := by
    rw [ph_mul, mul_sub, mul_one]
  rw [e, norm_mul, norm_ph hz, one_mul]

/-- If `X P = 2 B`, `9/8 ≤ P`, `|2 − P| ≤ (9/2) t` and `0 ≤ B ≤ t²`, then `|X − B| ≤ 4 t³`. -/
theorem abs_sub_le_of_mul_eq {X P B t : ℝ} (hXP : X * P = 2 * B) (hP : 9 / 8 ≤ P)
    (hP2 : |2 - P| ≤ 9 / 2 * t) (hB0 : 0 ≤ B) (hB : B ≤ t ^ 2) : |X - B| ≤ 4 * t ^ 3 := by
  have hPpos : 0 < P := by linarith
  have h1 : (X - B) * P = B * (2 - P) := by linear_combination hXP
  have h2 : |X - B| * P = B * |2 - P| := by
    have h : |(X - B) * P| = |B * (2 - P)| := by rw [h1]
    rwa [abs_mul, abs_mul, abs_of_pos hPpos, abs_of_nonneg hB0] at h
  have h3 : |X - B| * P ≤ t ^ 2 * (9 / 2 * t) := by
    rw [h2]
    exact mul_le_mul hB hP2 (abs_nonneg _) (sq_nonneg t)
  have h4 : |X - B| * (9 / 8) ≤ |X - B| * P := mul_le_mul_of_nonneg_left hP (abs_nonneg _)
  first | linarith [h3, h4] | nlinarith [h3, h4]

/-- The real arithmetic of (U8): `X` stands for `‖ph (1 + w) − 1‖²`, `n` for `‖1 + w‖`, `a`, `b`
for `Re w`, `Im w` and `t` for `‖w‖`. -/
theorem abs_sub_sq_le_of_ph {X n a b t : ℝ} (hX : X * n ^ 2 = 2 * n ^ 2 - 2 * n * (1 + a))
    (hn0 : 0 ≤ n) (hn : n ^ 2 = (1 + a) ^ 2 + b ^ 2) (hab : a ^ 2 + b ^ 2 = t ^ 2)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) : |X - b ^ 2| ≤ 4 * t ^ 3 := by
  have hb2 : b ^ 2 ≤ t ^ 2 := by first | linarith [sq_nonneg a] | nlinarith [sq_nonneg a]
  have ha2 : a ^ 2 ≤ t ^ 2 := by first | linarith [sq_nonneg b] | nlinarith [sq_nonneg b]
  obtain ⟨ha1, ha3⟩ := abs_le.mp (abs_le_of_sq_le_sq ha2 ht0)
  have hn2 : n ^ 2 = 1 + 2 * a + t ^ 2 := by linear_combination hn + hab
  have hnlo : 1 - t ≤ n := by
    have h6 : (1 - t) ^ 2 ≤ n ^ 2 := by first | linarith [hn2, ha1] | nlinarith [hn2, ha1]
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h6 hn0)
  have hnhi : n ≤ 1 + t := by
    have h7 : n ^ 2 ≤ (1 + t) ^ 2 := by first | linarith [hn2, ha3] | nlinarith [hn2, ha3]
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h7 (by linarith))
  have hnpos : 0 < n := by linarith
  have hXP : X * (n * (n + (1 + a))) = 2 * b ^ 2 := by
    have h5 : X * (n * (n + (1 + a))) * n = 2 * b ^ 2 * n := by
      linear_combination (n + (1 + a)) * hX + 2 * n * hn
    exact mul_right_cancel₀ hnpos.ne' h5
  have hm1 : (1 - t) * (1 - t) ≤ n * (1 + a) :=
    mul_le_mul hnlo (by linarith) (by linarith) hn0
  have hm2 : n * (1 + a) ≤ (1 + t) * (1 + t) :=
    mul_le_mul hnhi (by linarith) (by linarith) (by linarith)
  have htt : 0 ≤ t * (1 - 4 * t) := mul_nonneg ht0 (by linarith)
  have hq : 0 ≤ (1 - 4 * t) * (7 - 4 * t) := mul_nonneg (by linarith) (by linarith)
  have hP : 9 / 8 ≤ n * (n + (1 + a)) := by
    first | linarith [hm1, hq, hn2, ha1] | nlinarith [hm1, hq, hn2, ha1]
  have hP2 : |2 - n * (n + (1 + a))| ≤ 9 / 2 * t := by
    rw [abs_le]
    constructor
    · first | linarith [hm2, htt, hn2, ha3] | nlinarith [hm2, htt, hn2, ha3]
    · first
        | linarith [hm1, hn2, ha1, ht0, sq_nonneg t]
        | nlinarith [hm1, hn2, ha1, ht0, sq_nonneg t]
  exact abs_sub_le_of_mul_eq hXP hP hP2 (sq_nonneg b) hb2

/-- **H16dd, (U8) for one edge.** For `‖w‖ ≤ 1/4`,
`|‖ph (1 + w) − 1‖² − (Im w)²| ≤ 4 ‖w‖³`. -/
theorem sq_norm_ph_one_add_sub_one {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    |‖ph (1 + w) - 1‖ ^ 2 - w.im ^ 2| ≤ 4 * ‖w‖ ^ 3 := by
  have hu : (1 : ℂ) + w ≠ 0 := by
    intro h0
    have hw1 : w = -1 := by linear_combination h0
    rw [hw1, norm_neg, norm_one] at hw
    norm_num at hw
  have hre : ((1 : ℂ) + w).re = 1 + w.re := by
    first | rw [Complex.add_re, Complex.one_re] | simp
  have him : ((1 : ℂ) + w).im = w.im := by
    first | rw [Complex.add_im, Complex.one_im, zero_add] | simp
  have hn : ‖1 + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm (1 + w), Complex.normSq_apply, hre, him]
    ring
  have hab : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm w, Complex.normSq_apply]
    ring
  have hX : ‖ph (1 + w) - 1‖ ^ 2 * ‖1 + w‖ ^ 2 =
      2 * ‖1 + w‖ ^ 2 - 2 * ‖1 + w‖ * (1 + w.re) := by
    calc ‖ph (1 + w) - 1‖ ^ 2 * ‖1 + w‖ ^ 2 = (‖ph (1 + w) - 1‖ * ‖1 + w‖) ^ 2 := by ring
      _ = ‖(1 + w) - ((‖1 + w‖ : ℝ) : ℂ)‖ ^ 2 := by rw [norm_ph_sub_one_mul hu]
      _ = 2 * ‖1 + w‖ ^ 2 - 2 * ‖1 + w‖ * (1 + w).re := sq_norm_sub_ofReal_norm (1 + w)
      _ = 2 * ‖1 + w‖ ^ 2 - 2 * ‖1 + w‖ * (1 + w.re) := by rw [hre]
  exact abs_sub_sq_le_of_ph hX (norm_nonneg _) hn hab (norm_nonneg w) hw

/-- **H16dd, (U8) and (U9) at one site.** For `0 < h` and `4 h ≤ ‖z‖`, the two forward edges of
the model phase `ph` at `z` carry `h² / ‖z‖²` up to `8 h³ / ‖z‖³`. -/
theorem vortex_edge_pair {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 4 * h ≤ ‖z‖) :
    |‖ph (z - (h : ℂ)) - ph z‖ ^ 2 + ‖ph (z - (h : ℂ) * Complex.I) - ph z‖ ^ 2
        - h ^ 2 / ‖z‖ ^ 2| ≤ 8 * h ^ 3 / ‖z‖ ^ 3 := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = -(h : ℂ) / z := ⟨_, rfl⟩
  have hzw : w * z = -(h : ℂ) := (eq_div_iff hz0).mp hw
  have hwn : ‖w‖ = h / ‖z‖ := by
    rw [hw, norm_div, norm_neg, Complex.norm_of_nonneg hh.le]
  have hw4 : ‖w‖ ≤ 1 / 4 := by
    rw [hwn, div_le_iff₀ hzpos]
    linarith
  have hwI : ‖w * Complex.I‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_I, mul_one]
  have him : (w * Complex.I).im = w.re := by
    first | (rw [Complex.mul_im, Complex.I_re, Complex.I_im]; ring) | simp
  have e1 : z - (h : ℂ) = z * (1 + w) := by linear_combination (-1 : ℂ) * hzw
  have e2 : z - (h : ℂ) * Complex.I = z * (1 + w * Complex.I) := by
    linear_combination (-Complex.I) * hzw
  have E1 : ‖ph (z - (h : ℂ)) - ph z‖ = ‖ph (1 + w) - 1‖ := by
    rw [e1]
    exact norm_ph_mul_one_add_sub hz0 w
  have E2 : ‖ph (z - (h : ℂ) * Complex.I) - ph z‖ = ‖ph (1 + w * Complex.I) - 1‖ := by
    rw [e2]
    exact norm_ph_mul_one_add_sub hz0 (w * Complex.I)
  have k1 : |‖ph (1 + w) - 1‖ ^ 2 - w.im ^ 2| ≤ 4 * ‖w‖ ^ 3 :=
    sq_norm_ph_one_add_sub_one hw4
  have k2 : |‖ph (1 + w * Complex.I) - 1‖ ^ 2 - w.re ^ 2| ≤ 4 * ‖w‖ ^ 3 := by
    have k := sq_norm_ph_one_add_sub_one (w := w * Complex.I) (by rw [hwI]; exact hw4)
    rwa [hwI, him] at k
  have hab : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm w, Complex.normSq_apply]
    ring
  have hsq : h ^ 2 / ‖z‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [hab, hwn, div_pow]
  have hcube : 8 * h ^ 3 / ‖z‖ ^ 3 = 8 * ‖w‖ ^ 3 := by
    rw [hwn, div_pow]
    ring
  obtain ⟨k1l, k1u⟩ := abs_le.mp k1
  obtain ⟨k2l, k2u⟩ := abs_le.mp k2
  rw [E1, E2, hcube, hsq, abs_le]
  constructor <;> linarith

end BLT

end

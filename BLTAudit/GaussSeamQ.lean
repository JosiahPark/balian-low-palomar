module

public import BLTAudit.Basic
public import BLTAudit.ZakGluing
public import BLTAudit.GaussOuterSum

@[expose] public section

/-!
# J1. The `q`-seam sites of the Gaussian phase array (§3.2, under [HZ])

Paper §3.2: "the only seams are identified by the smooth, exact gluing (U1)". At a site `(0, r)` the
`q`-edge of `zakExt d (gaussPhase d)` goes from `gridPt 0 r` (where `y = 0`) to `gridPt 1 r` (where
`y = (d − 1)/d`); by the periodicity `F (x, y + 1) = F (x, y)` of (U1) the second phase is the phase of
`θ` at the point `gridPt 0 r − h` next to `gridPt 0 r`, so the edge is again `O(h)`. Notation as in I4:
`h = 1/d`, `z₀ = zakZeroPt`, `ρ p = ‖gridPt p.1 p.2 − z₀‖`, `θ = thetaI`, and the two edge terms of
`zakEnergy d ζ` at `p` are `‖ζ (a, b + 1) − ζ (a, b)‖ ^ 2 + ‖mag d b * ζ (a + 1, b) − ζ (a, b)‖ ^ 2`,
`a = p.1.val`, `b = p.2.val`, with `ζ = zakExt d (gaussPhase d)`. Proved here:

* `neg_one_val_div`: for `2 ≤ d`, `(−1 : ZMod d).val / d = −(1/d) + 1` (`val_add_val_neg` of H16df);
* `gridPt_zero_sub`: `gridPt 0 r − h = (−h) − (r.val / d) i`;
* `gaussPhase_one_eq`: for `2 ≤ d`, `gaussPhase d 1 r = ph (θ (gridPt 0 r − h))` (`gaussZak_add_one_right`
  of C2 at `y = −1/d`, `ph_gaussZak` of H15);
* `norm_sub_zakZeroPt_le_two_of_abs`: `‖(y − x i) − z₀‖ ≤ 2` when `|x − 1/2| ≤ 1` and `|y − 1/2| ≤ 1`
  (the proof of `norm_sub_zakZeroPt_le_two` of H7, which needs `x, y ∈ [0, 1]`);
* `qseam_site_le`: at a site with `q = 0`, `r.val + 1 < d` and `‖θ (gridPt q r)‖ ≥ c₀ > 0`, where `θ` is
  `M`-Lipschitz on the disk of radius `2` around `z₀`, the two edge terms total at most
  `(A² + (A + 2π)²) h²`, `A = 2 M / c₀` (as `outer_site_le` of I4, with `gridPt 0 r − h` in place of
  `gridPt (q + 1) r`);
* `gauss_qseam_sum_le` (item J1): assuming `GaussZeroUnique` ([HZ], used only as a hypothesis), for every
  `R > 0` there is `C` such that for every `d` and every finite set `S` of sites with `R ≤ ρ p`,
  `p.1 = 0` and `p.2.val + 1 < d`, the two edge terms of `zakEnergy d (zakExt d (gaussPhase d))` summed
  over `S` total at most `C`. Here `C = A² + (A + 2π)²` with `A = 4 M / (c R)`, `c` of
  `gaussZak_ge_linear` (H7) and `M` of `thetaI_lipschitz_ball` (I4), neither explicit; `d²` bounds the
  number of sites (there are at most `d` of them, so the sum is even `O(1/d)`, which is not stated).
  Oddness of `d` is not used; for `d = 1` no site has `p.2.val + 1 < d`.

What this file does NOT prove: [HZ] itself; the `r`-seam sites `p.2.val + 1 = d` (J2) and the corner
`(0, d − 1)`; the assembly of the regions into (U4) (J3, J4); hence not (3.3), [HV₂] or [HU]; and
nothing toward [HL], Theorem 4.1 or Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

namespace BLT

section Seam

variable {d : ℕ} [NeZero d]

/-- For `2 ≤ d`, `(−1 : ZMod d).val / d = −(1/d) + 1`. -/
theorem neg_one_val_div (hd : 2 ≤ d) :
    (((-1 : ZMod d)).val : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) + 1 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega)
  have hne : (1 : ZMod d) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at h1
    exact absurd h1 (by norm_num)
  have hs := val_add_val_neg (1 : ZMod d) hne
  rw [h1] at hs
  have hsR : (1 : ℝ) + (((-1 : ZMod d)).val : ℝ) = (d : ℝ) := by exact_mod_cast hs
  have hdd : 1 / (d : ℝ) * (d : ℝ) = 1 := by
    first
      | exact one_div_mul_cancel hd0.ne'
      | rw [div_mul_eq_mul_div, one_mul, div_self hd0.ne']
      | field_simp
  have e : (-(1 / (d : ℝ)) + 1) * (d : ℝ) = (d : ℝ) - 1 := by
    linear_combination (-1 : ℝ) * hdd
  rw [div_eq_iff hd0.ne', e]
  linarith

/-- `gridPt 0 r − h = (−h) − (r.val / d) i`. -/
theorem gridPt_zero_sub (r : ZMod d) :
    gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ) =
      (((-(1 / (d : ℝ)) : ℝ) : ℂ) - (((r.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold gridPt
  first
    | (simp only [neg_zero, ZMod.val_zero, Nat.cast_zero, zero_div]
       push_cast
       ring)
    | (simp
       ring)
    | simp

/-- The `q`-neighbour across the seam: `gaussPhase d 1 r = ph (θ (gridPt 0 r − h))` for `2 ≤ d`. -/
theorem gaussPhase_one_eq (hd : 2 ≤ d) (r : ZMod d) :
    gaussPhase d 1 r = ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ))) := by
  have e1 : gaussPhase d 1 r =
      ph (gaussZak ((r.val : ℝ) / (d : ℝ)) (-(1 / (d : ℝ)) + 1)) := by
    unfold gaussPhase
    rw [neg_one_val_div hd]
  rw [e1, gaussZak_add_one_right, ph_gaussZak, gridPt_zero_sub r]

end Seam

/-- The point `(y − x i) − z₀` has norm at most `2` when `|x − 1/2| ≤ 1` and `|y − 1/2| ≤ 1`. -/
theorem norm_sub_zakZeroPt_le_two_of_abs {x y : ℝ} (hx : |x - 1 / 2| ≤ 1) (hy : |y - 1 / 2| ≤ 1) :
    ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ ≤ 2 := by
  have hre : (((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt).re = y - 1 / 2 := by
    simp only [zakZeroPt, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt).im = -(x - 1 / 2) := by
    simp only [zakZeroPt, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre, him, abs_neg]
  linarith

section Site

variable {d : ℕ} [NeZero d]

/-- One site with `q = 0` and `r.val + 1 < d`, where `θ` is `M`-Lipschitz on the disk and
`‖θ (gridPt q r)‖ ≥ c₀`: the two edge terms total at most `(A² + (A + 2π)²) h²`, `A = 2 M / c₀`. -/
theorem qseam_site_le {M c₀ A : ℝ} (hc₀ : 0 < c₀) (hA : 2 * M / c₀ = A)
    (hlip : ∀ z w : ℂ, ‖z - zakZeroPt‖ ≤ 2 → ‖w - zakZeroPt‖ ≤ 2 →
      ‖thetaI w - thetaI z‖ ≤ M * ‖w - z‖)
    (q r : ZMod d) (hq : q = 0) (hr : r.val + 1 < d) (hlow : c₀ ≤ ‖thetaI (gridPt q r)‖) :
    ‖zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) -
        zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 +
      ‖mag d (r.val : ℤ) * zakExt d (gaussPhase d) ((q.val : ℤ) + 1, (r.val : ℤ)) -
        zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 ≤
      (A ^ 2 + (A + 2 * Real.pi) ^ 2) * (1 / (d : ℝ)) ^ 2 := by
  subst hq
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  have hd2 : 2 ≤ d := by omega
  have hhalf : 1 / (d : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd2)
  obtain ⟨u1, u2, u3⟩ := zakExt_site_succ (gaussPhase d) 0 r hr
  rw [u1, u2, u3, zero_add, gaussPhase_one_eq hd2 r, gaussPhase_eq_ph_thetaI 0 r,
    gaussPhase_eq_ph_thetaI 0 (r + 1)]
  have hnr : gridPt (0 : ZMod d) (r + 1) - gridPt 0 r = -(((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [gridPt_add_one_snd 0 r hr]
    ring
  have hnq : (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ)) - gridPt 0 r =
      -((1 / (d : ℝ) : ℝ) : ℂ) := by ring
  have hnrn : ‖gridPt (0 : ZMod d) (r + 1) - gridPt 0 r‖ = 1 / (d : ℝ) := by
    rw [hnr, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg h1d.le]
  have hnqn : ‖(gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ)) - gridPt 0 r‖ = 1 / (d : ℝ) := by
    rw [hnq, norm_neg, Complex.norm_of_nonneg h1d.le]
  have hx0 : 0 ≤ (r.val : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) hd.le
  have hx1 : (r.val : ℝ) / (d : ℝ) < 1 := val_div_lt_one r
  have hx : |(r.val : ℝ) / (d : ℝ) - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |-(1 / (d : ℝ)) - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw2 : ‖(gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ)) - zakZeroPt‖ ≤ 2 := by
    rw [gridPt_zero_sub r]
    exact norm_sub_zakZeroPt_le_two_of_abs hx hy
  have eR := norm_ph_thetaI_sub_le hc₀ hlow
    (hlip _ _ (norm_gridPt_sub_zakZeroPt_le_two 0 r) (norm_gridPt_sub_zakZeroPt_le_two 0 (r + 1)))
  have eQ := norm_ph_thetaI_sub_le hc₀ hlow
    (hlip _ _ (norm_gridPt_sub_zakZeroPt_le_two 0 r) hw2)
  rw [hnrn] at eR
  rw [hnqn] at eQ
  have hA' : 2 * M * (1 / (d : ℝ)) / c₀ = A * (1 / (d : ℝ)) := by
    rw [← hA]
    ring
  rw [hA'] at eR eQ
  have hph : ‖ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ)))‖ ≤ 1 :=
    norm_ph_le_one _
  have hm := norm_mag_sub_one_le (d := d) (ZMod.val_lt r)
  have hmq : ‖mag d (r.val : ℤ) * ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ))) -
      ph (thetaI (gridPt 0 r))‖ ≤ A * (1 / (d : ℝ)) + 2 * Real.pi * (1 / (d : ℝ)) := by
    have e : mag d (r.val : ℤ) * ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ))) -
        ph (thetaI (gridPt 0 r)) =
        (ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ))) - ph (thetaI (gridPt 0 r))) +
          (mag d (r.val : ℤ) - 1) *
            ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ))) := by ring
    have h := norm_add_le
      (ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ))) - ph (thetaI (gridPt 0 r)))
      ((mag d (r.val : ℤ) - 1) * ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ))))
    rw [← e] at h
    have h' : ‖(mag d (r.val : ℤ) - 1) *
        ph (thetaI (gridPt (0 : ZMod d) r - ((1 / (d : ℝ) : ℝ) : ℂ)))‖ ≤
        ‖mag d (r.val : ℤ) - 1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hph
    linarith
  have s1 := pow_le_pow_left₀ (norm_nonneg _) eR 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) hmq 2
  calc _ ≤ (A * (1 / (d : ℝ))) ^ 2 +
        (A * (1 / (d : ℝ)) + 2 * Real.pi * (1 / (d : ℝ))) ^ 2 := add_le_add s1 s2
    _ = (A ^ 2 + (A + 2 * Real.pi) ^ 2) * (1 / (d : ℝ)) ^ 2 := by ring

end Site

/-- **J1.** Under [HZ], for `R > 0` there is `C` such that for every `d`, the two edge terms of
`zakEnergy d (zakExt d (gaussPhase d))` over any set of sites with `R ≤ ρ p`, `p.1 = 0` and
`p.2.val + 1 < d` (the `q`-seam) total at most `C`. -/
theorem gauss_qseam_sum_le (hz : GaussZeroUnique) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d] (S : Finset (ZMod d × ZMod d)),
      (∀ p ∈ S, R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 = 0 ∧ p.2.val + 1 < d) →
      ∑ p ∈ S,
        (‖zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
          ‖mag d (p.2.val : ℤ) * zakExt d (gaussPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) ≤ C := by
  obtain ⟨c, hc, hlin⟩ := gaussZak_ge_linear hz
  obtain ⟨M, -, hlip⟩ := thetaI_lipschitz_ball
  have hc₀ : 0 < c * R / 2 := div_pos (mul_pos hc hR) (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = (2 * M / (c * R / 2)) ^ 2 + (2 * M / (c * R / 2) + 2 * Real.pi) ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  refine ⟨B, ?_⟩
  intro d _ S hS
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsite : ∀ p ∈ S,
      (‖zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
          ‖mag d (p.2.val : ℤ) * zakExt d (gaussPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) ≤
        B * (1 / (d : ℝ)) ^ 2 := by
    intro p hp
    obtain ⟨hρ, hq, hr⟩ := hS p hp
    rw [hB]
    exact qseam_site_le (A := 2 * M / (c * R / 2)) hc₀ rfl hlip p.1 p.2 hq hr
      (norm_thetaI_gridPt_ge hc hlin p.1 p.2 hρ)
  have h1 : S.card ≤ Fintype.card (ZMod d × ZMod d) := Finset.card_le_univ _
  rw [Fintype.card_prod, ZMod.card] at h1
  have h2 : (S.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h : (S.card : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast h1
    calc (S.card : ℝ) ≤ ((d * d : ℕ) : ℝ) := h
      _ = (d : ℝ) ^ 2 := by first | (push_cast; ring) | (rw [Nat.cast_mul]; ring)
  have hn : (d : ℝ) ^ 2 * (1 / (d : ℝ)) ^ 2 = 1 := by
    first
      | (rw [← mul_pow, mul_one_div_cancel hd.ne', one_pow])
      | field_simp
  calc _ ≤ ∑ p ∈ S, B * (1 / (d : ℝ)) ^ 2 := Finset.sum_le_sum hsite
    _ = (S.card : ℝ) * (B * (1 / (d : ℝ)) ^ 2) := by
        first
          | rw [Finset.sum_const, nsmul_eq_mul]
          | simp
    _ ≤ (d : ℝ) ^ 2 * (B * (1 / (d : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg hB0 (sq_nonneg _))
    _ = B := by
        have e : (d : ℝ) ^ 2 * (B * (1 / (d : ℝ)) ^ 2) = B * ((d : ℝ) ^ 2 * (1 / (d : ℝ)) ^ 2) := by
          ring
        rw [e, hn, mul_one]

end BLT

end

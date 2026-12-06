module

public import BLTAudit.Basic
public import BLTAudit.ZakGluing
public import BLTAudit.GaussOuterSum
public import BLTAudit.GaussSeamQ

@[expose] public section

/-!
# J2. The `r`-seam sites of the Gaussian phase array (§3.2, under [HZ])

Paper §3.2: "the only seams are identified by the smooth, exact gluing (U1)". At a site `(q, r)` with
`r.val + 1 = d` the `r`-edge of `zakExt d (gaussPhase d)` crosses the twisted seam:
`zakExt d u (q.val, d) = twistFactor d q.val 1 * u q 0`. By the quasi-periodicity
`F (x + 1, y) = e^{2πi y} F (x, y)` of (U1), for `u = gaussPhase d` this is the phase of `θ` at the point
`gridPt q r − h i` next to `gridPt q r`, so the edge is again `O(h)`; the `q`-edge is untwisted. Notation
as in I4: `h = 1/d`, `z₀ = zakZeroPt`, `ρ p = ‖gridPt p.1 p.2 − z₀‖`, `θ = thetaI`, and the two edge
terms of `zakEnergy d ζ` at `p` are `‖ζ (a, b + 1) − ζ (a, b)‖ ^ 2 + ‖mag d b * ζ (a + 1, b) − ζ (a, b)‖ ^ 2`,
`a = p.1.val`, `b = p.2.val`, with `ζ = zakExt d (gaussPhase d)`. Proved here:

* `ph_of_norm_eq_one`: `ph w = w` when `‖w‖ = 1`;
* `gaussPhase_zero_right`: `gaussPhase d q 0 = ph (F (0, (−q).val / d))`;
* `twistFactor_one_eq_exp`: for `q ≠ 0`, `twistFactor d q.val 1 = e^{2πi y}` with `y = (−q).val / d`
  (`(−q).val = d − q.val` by `val_add_val_neg` of H16df);
* `gridPt_rseam_sub`: for `r.val + 1 = d`, `gridPt q r − h i = y − 1 · i`;
* `zakExt_gaussPhase_rseam`: for `q ≠ 0` and `r.val + 1 = d`,
  `zakExt d (gaussPhase d) (q.val, r.val + 1) = ph (θ (gridPt q r − h i))` (`gaussZak_add_one_left` of C2
  at `x = 0`, `ph_mul` of H11, `ph_gaussZak` of H15);
* `zakExt_site_base`, `zakExt_succ_fst`: `zakExt d u (q.val, r.val) = u q r` and
  `zakExt d u (q.val + 1, r.val) = u (q + 1) r` for all `q r` (the `q`-gluing is untwisted; the third
  part of `zakExt_site_succ` of I4 without its hypothesis);
* `rseam_site_le`: at a site with `q ≠ 0`, `r.val + 1 = d` and `‖θ (gridPt q r)‖ ≥ c₀ > 0`, where `θ` is
  `M`-Lipschitz on the disk of radius `2` around `z₀`, the two edge terms total at most
  `(A² + (A + 2π)²) h²`, `A = 2 M / c₀` (as `outer_site_le` of I4; the new point lies within `2` of
  `z₀` by `norm_sub_zakZeroPt_le_two_of_abs` of J1);
* `gauss_rseam_sum_le` (item J2): assuming `GaussZeroUnique` ([HZ], used only as a hypothesis), for every
  `R > 0` there is `C` such that for every `d` and every finite set `S` of sites with `R ≤ ρ p`,
  `p.1 ≠ 0` and `p.2.val + 1 = d`, the two edge terms of `zakEnergy d (zakExt d (gaussPhase d))` summed
  over `S` total at most `C`, with `C = A² + (A + 2π)²`, `A = 4 M / (c R)` as in I4 and J1 (`c` of H7,
  `M` of `thetaI_lipschitz_ball`, neither explicit) and `d²` bounding the number of sites. Oddness of
  `d` is not used.

What this file does NOT prove: [HZ] itself; the corner site `(0, d − 1)`, where both edges cross a seam
(J3 and J4 bound it by `8`); the assembly of the regions into (U4) (J3, J4); hence not (3.3), [HV₂] or
[HU]; and nothing toward [HL], Theorem 4.1 or Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- A unimodular number is its own phase. -/
theorem ph_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : ph w = w := by
  unfold ph
  rw [hw, Complex.ofReal_one, div_one]

section Seam

variable {d : ℕ} [NeZero d]

/-- `gaussPhase d q 0 = ph (F (0, (−q).val / d))`. -/
theorem gaussPhase_zero_right (q : ZMod d) :
    gaussPhase d q 0 = ph (gaussZak 0 (((-q).val : ℝ) / (d : ℝ))) := by
  unfold gaussPhase
  rw [ZMod.val_zero, Nat.cast_zero, zero_div]

/-- For `q ≠ 0`, `twistFactor d q.val 1 = e^{2πi y}` with `y = (−q).val / d`. -/
theorem twistFactor_one_eq_exp (q : ZMod d) (hq : q ≠ 0) :
    twistFactor d (q.val : ℤ) 1 =
      Complex.exp (2 * Real.pi * Complex.I * ((((-q).val : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsC : ((q.val : ℂ) + ((-q).val : ℂ)) = (d : ℂ) := by exact_mod_cast val_add_val_neg q hq
  have key : (((-q).val : ℂ)) = (d : ℂ) - (q.val : ℂ) := by linear_combination hsC
  have hyC : ((((-q).val : ℝ) / (d : ℝ) : ℝ) : ℂ) = 1 - (q.val : ℂ) / (d : ℂ) := by
    first
      | (rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, key, sub_div,
          div_self hdC])
      | (push_cast
         rw [key, sub_div, div_self hdC])
  rw [hyC]
  unfold twistFactor
  have e : 2 * (Real.pi : ℂ) * Complex.I * (1 - (q.val : ℂ) / (d : ℂ)) =
      2 * Real.pi * Complex.I +
        (-2 * Real.pi * Complex.I * (((q.val : ℤ) : ℂ)) / (d : ℂ) * ((1 : ℤ) : ℂ)) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- For `r.val + 1 = d`, `gridPt q r − h i = y − 1 · i` with `y = (−q).val / d`. -/
theorem gridPt_rseam_sub (q r : ZMod d) (hr : r.val + 1 = d) :
    gridPt q r - ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I =
      ((((-q).val : ℝ) / (d : ℝ) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hrR : (r.val : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hr
  have h : (r.val : ℝ) / (d : ℝ) + 1 / (d : ℝ) = 1 := by
    first
      | rw [← add_div, hrR, div_self hd.ne']
      | (field_simp; linarith)
  have h' : ((1 : ℝ) : ℂ) = (((r.val : ℝ) / (d : ℝ) : ℝ) : ℂ) + ((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, h]
  unfold gridPt
  rw [h']
  ring

/-- Across the `r`-seam: for `q ≠ 0` and `r.val + 1 = d`,
`zakExt d (gaussPhase d) (q.val, r.val + 1) = ph (θ (gridPt q r − h i))`. -/
theorem zakExt_gaussPhase_rseam (q r : ZMod d) (hq : q ≠ 0) (hr : r.val + 1 = d) :
    zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) =
      ph (thetaI (gridPt q r - ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  have hz1 : (r.val : ℤ) + 1 = (d : ℤ) := by exact_mod_cast hr
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hdiv : (d : ℤ) / (d : ℤ) = 1 := by
    first
      | exact Int.ediv_self hd0
      | simp [hd0]
  have hc1 : (((q.val : ℤ)) : ZMod d) = q := by
    first
      | rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      | simp
  have hc2 : (((d : ℤ)) : ZMod d) = 0 := by
    first
      | rw [Int.cast_natCast, ZMod.natCast_self]
      | simp
  have e0 : zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) =
      twistFactor d (q.val : ℤ) (((r.val : ℤ) + 1) / (d : ℤ)) *
        gaussPhase d (((q.val : ℤ)) : ZMod d) ((((r.val : ℤ) + 1 : ℤ)) : ZMod d) := rfl
  have hn : ‖Complex.exp (2 * Real.pi * Complex.I * ((((-q).val : ℝ) / (d : ℝ) : ℝ) : ℂ))‖ = 1 := by
    have e : 2 * (Real.pi : ℂ) * Complex.I * ((((-q).val : ℝ) / (d : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi * (((-q).val : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e]
    exact Complex.norm_exp_ofReal_mul_I _
  have h01 := gaussZak_add_one_left 0 (((-q).val : ℝ) / (d : ℝ))
  rw [zero_add] at h01
  rw [e0, hz1, hdiv, hc1, hc2, twistFactor_one_eq_exp q hq, gaussPhase_zero_right q,
    gridPt_rseam_sub q r hr, ← ph_gaussZak, h01, ph_mul, ph_of_norm_eq_one hn]

/-- The continuation at a site: `zakExt d u (q.val, r.val) = u q r`. -/
theorem zakExt_site_base (u : ZMod d → ZMod d → ℂ) (q r : ZMod d) :
    zakExt d u ((q.val : ℤ), (r.val : ℤ)) = u q r := by
  rw [zakExt_of_lt u (ZMod.val_lt q) (ZMod.val_lt r)]
  simp only [ZMod.natCast_zmod_val]

/-- The `q`-gluing is untwisted: `zakExt d u (q.val + 1, r.val) = u (q + 1) r` for all `q r`. -/
theorem zakExt_succ_fst (u : ZMod d → ZMod d → ℂ) (q r : ZMod d) :
    zakExt d u ((q.val : ℤ) + 1, (r.val : ℤ)) = u (q + 1) r := by
  have hdiv : (r.val : ℤ) / (d : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt r)
  have h0 : twistFactor d ((q.val : ℤ) + 1) 0 = 1 := by
    unfold twistFactor
    simp
  have e : zakExt d u ((q.val : ℤ) + 1, (r.val : ℤ)) =
      twistFactor d ((q.val : ℤ) + 1) ((r.val : ℤ) / (d : ℤ)) *
        u ((((q.val : ℤ) + 1 : ℤ)) : ZMod d) (((r.val : ℤ)) : ZMod d) := rfl
  have e1 : ((((q.val : ℤ) + 1 : ℤ)) : ZMod d) = q + 1 := by
    first
      | rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
      | simp
  have e2 : (((r.val : ℤ)) : ZMod d) = r := by
    first
      | rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      | simp
  rw [e, hdiv, h0, one_mul, e1, e2]

/-- One site with `q ≠ 0` and `r.val + 1 = d`, where `θ` is `M`-Lipschitz on the disk and
`‖θ (gridPt q r)‖ ≥ c₀`: the two edge terms total at most `(A² + (A + 2π)²) h²`, `A = 2 M / c₀`. -/
theorem rseam_site_le {M c₀ A : ℝ} (hc₀ : 0 < c₀) (hA : 2 * M / c₀ = A)
    (hlip : ∀ z w : ℂ, ‖z - zakZeroPt‖ ≤ 2 → ‖w - zakZeroPt‖ ≤ 2 →
      ‖thetaI w - thetaI z‖ ≤ M * ‖w - z‖)
    (q r : ZMod d) (hq : q ≠ 0) (hr : r.val + 1 = d) (hlow : c₀ ≤ ‖thetaI (gridPt q r)‖) :
    ‖zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) -
        zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 +
      ‖mag d (r.val : ℤ) * zakExt d (gaussPhase d) ((q.val : ℤ) + 1, (r.val : ℤ)) -
        zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 ≤
      (A ^ 2 + (A + 2 * Real.pi) ^ 2) * (1 / (d : ℝ)) ^ 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  rw [zakExt_gaussPhase_rseam q r hq hr, zakExt_site_base, zakExt_succ_fst,
    gaussPhase_eq_ph_thetaI q r, gaussPhase_eq_ph_thetaI (q + 1) r]
  have hnr : (gridPt q r - ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) - gridPt q r =
      -(((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by ring
  have hnq : gridPt (q + 1) r - gridPt q r = -((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [gridPt_add_one_fst q r hq]
    ring
  have hnrn : ‖(gridPt q r - ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) - gridPt q r‖ = 1 / (d : ℝ) := by
    rw [hnr, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg h1d.le]
  have hnqn : ‖gridPt (q + 1) r - gridPt q r‖ = 1 / (d : ℝ) := by
    rw [hnq, norm_neg, Complex.norm_of_nonneg h1d.le]
  have hy0 : 0 ≤ ((-q).val : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) hd.le
  have hy1 : ((-q).val : ℝ) / (d : ℝ) < 1 := val_div_lt_one (-q)
  have hx : |(1 : ℝ) - 1 / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> norm_num
  have hy : |((-q).val : ℝ) / (d : ℝ) - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw2 : ‖(gridPt q r - ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) - zakZeroPt‖ ≤ 2 := by
    rw [gridPt_rseam_sub q r hr]
    exact norm_sub_zakZeroPt_le_two_of_abs hx hy
  have eR := norm_ph_thetaI_sub_le hc₀ hlow
    (hlip _ _ (norm_gridPt_sub_zakZeroPt_le_two q r) hw2)
  have eQ := norm_ph_thetaI_sub_le hc₀ hlow
    (hlip _ _ (norm_gridPt_sub_zakZeroPt_le_two q r) (norm_gridPt_sub_zakZeroPt_le_two (q + 1) r))
  rw [hnrn] at eR
  rw [hnqn] at eQ
  have hA' : 2 * M * (1 / (d : ℝ)) / c₀ = A * (1 / (d : ℝ)) := by
    rw [← hA]
    ring
  rw [hA'] at eR eQ
  have hph : ‖ph (thetaI (gridPt (q + 1) r))‖ ≤ 1 := norm_ph_le_one _
  have hm := norm_mag_sub_one_le (d := d) (ZMod.val_lt r)
  have hmq : ‖mag d (r.val : ℤ) * ph (thetaI (gridPt (q + 1) r)) - ph (thetaI (gridPt q r))‖ ≤
      A * (1 / (d : ℝ)) + 2 * Real.pi * (1 / (d : ℝ)) := by
    have e : mag d (r.val : ℤ) * ph (thetaI (gridPt (q + 1) r)) - ph (thetaI (gridPt q r)) =
        (ph (thetaI (gridPt (q + 1) r)) - ph (thetaI (gridPt q r))) +
          (mag d (r.val : ℤ) - 1) * ph (thetaI (gridPt (q + 1) r)) := by ring
    have h := norm_add_le (ph (thetaI (gridPt (q + 1) r)) - ph (thetaI (gridPt q r)))
      ((mag d (r.val : ℤ) - 1) * ph (thetaI (gridPt (q + 1) r)))
    rw [← e] at h
    have h' : ‖(mag d (r.val : ℤ) - 1) * ph (thetaI (gridPt (q + 1) r))‖ ≤
        ‖mag d (r.val : ℤ) - 1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hph
    linarith
  have s1 := pow_le_pow_left₀ (norm_nonneg _) eR 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) hmq 2
  calc _ ≤ (A * (1 / (d : ℝ))) ^ 2 +
        (A * (1 / (d : ℝ)) + 2 * Real.pi * (1 / (d : ℝ))) ^ 2 := add_le_add s1 s2
    _ = (A ^ 2 + (A + 2 * Real.pi) ^ 2) * (1 / (d : ℝ)) ^ 2 := by ring

end Seam

/-- **J2.** Under [HZ], for `R > 0` there is `C` such that for every `d`, the two edge terms of
`zakEnergy d (zakExt d (gaussPhase d))` over any set of sites with `R ≤ ρ p`, `p.1 ≠ 0` and
`p.2.val + 1 = d` (the `r`-seam) total at most `C`. -/
theorem gauss_rseam_sum_le (hz : GaussZeroUnique) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d] (S : Finset (ZMod d × ZMod d)),
      (∀ p ∈ S, R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 ≠ 0 ∧ p.2.val + 1 = d) →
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
    exact rseam_site_le (A := 2 * M / (c * R / 2)) hc₀ rfl hlip p.1 p.2 hq hr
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

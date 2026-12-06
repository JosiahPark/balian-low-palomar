module

public import BLTAudit.Basic
public import BLTAudit.Candidates
public import BLTAudit.GaussLinearGlobal
public import BLTAudit.PhasePerturbation
public import BLTAudit.GaussPhaseNearZero
public import BLTAudit.VortexLatticeSum

@[expose] public section

/-!
# I4. The sites outside the disk, away from the seams, for the Gaussian phase (§3.2, under [HZ])

Paper §3.2, "on basepoints outside `B_R(z₀)`": there `‖θ z‖ ≥ c ρ / 2` and `θ` is Lipschitz, so the
phase `U = gaussPhase d` of `F` moves by `O(h / R)` along an edge (`h = 1/d`), a site contributes
`O(h² / R²)`, and the `d²` sites contribute `O(1 / R²)`. Notation: `z₀ = zakZeroPt`,
`ρ p = ‖gridPt p.1 p.2 − z₀‖`, `θ = thetaI`, and the two edge terms of `zakEnergy d ζ` at `p` are
`‖ζ (a, b + 1) − ζ (a, b)‖ ^ 2 + ‖mag d b * ζ (a + 1, b) − ζ (a, b)‖ ^ 2`, `a = p.1.val`,
`b = p.2.val`, with `ζ = zakExt d (gaussPhase d)`. Proved here (oddness of `d` is not used):

* `gauss_le_two`: `gauss x ≤ 2`;
* `thetaI_lipschitz_ball`: `θ` is `M`-Lipschitz on the closed disk of radius `2` around `z₀`
  (mean value inequality, `θ` entire so `deriv θ` is continuous and bounded on the compact disk);
* `norm_ph_thetaI_sub_le`: if `‖θ z‖ ≥ c₀ > 0` and `‖θ w − θ z‖ ≤ M ‖w − z‖` then
  `‖ph (θ w) − ph (θ z)‖ ≤ 2 M ‖w − z‖ / c₀` (`norm_ph_sub_ph_le` of H11);
* `gaussPhase_eq_ph_thetaI`, `norm_gridPt_sub_zakZeroPt_le_two`, `norm_thetaI_gridPt_ge`: `U = ph ∘ θ`
  at the grid point (`ph_gaussZak` of H15), the grid lies in the disk of radius `2`, and under
  `gaussZak_ge_linear` of H7 (with `gauss ≤ 2`) `‖θ (gridPt q r)‖ ≥ c R / 2` when `ρ ≥ R`;
* `zakExt_site_succ`: for `r.val + 1 < d` and every `q`, `zakExt d u` at a site and its two forward
  neighbours is `u q r`, `u q (r + 1)`, `u (q + 1) r` (`zakExt_site` of H16dg needs `q.val + 1 < d`; here
  the case `q.val + 1 = d` is covered by the untwisted `q`-gluing);
* `outer_site_le`: at a site with `q ≠ 0`, `r.val + 1 < d` and `‖θ (gridPt q r)‖ ≥ c₀` the two edge
  terms total at most `(A² + (A + 2π)²) h²`, `A = 2 M / c₀` (`gridPt_add_one_fst`,
  `gridPt_add_one_snd` of H16df, `norm_mag_sub_one_le` of H16dg);
* `gauss_outer_sum_le_of_sites`, `gauss_outer_sum_le` (item I4): assuming `GaussZeroUnique` ([HZ], used
  only as a hypothesis), for every `R > 0` there is `C` such that for every `d`, the two edge terms of
  `zakEnergy d (zakExt d (gaussPhase d))` summed over any set of sites with `R ≤ ρ p`, `p.1 ≠ 0` and
  `p.2.val + 1 < d` (in particular over `outerSites d R`, all of them) total at most `C`. Here
  `C = A² + (A + 2π)²` with `A = 4 M / (c R)`, `c` of H7 and `M` of `thetaI_lipschitz_ball` (not
  explicit), and `d²` bounds the number of sites.

What this file does NOT prove: [HZ] itself, the seam edges (`p.1 = 0` or `p.2.val + 1 = d`, where the
gluing (U1) and the twist of `zakExt` enter), the core and annulus sites (I1, I3 have them), hence not
(U4), (3.3), [HV₂] or [HU]; and nothing toward [HL], Theorem 4.1 or Theorem 1.1: H3 and H14 keep these
as named hypotheses.
-/

noncomputable section

namespace BLT

/-- `gauss x ≤ 2` (indeed `2^{1/4}`). -/
theorem gauss_le_two (x : ℝ) : gauss x ≤ 2 := by
  have h1 : Real.exp (-Real.pi * x ^ 2) ≤ 1 := by
    have h0 : 0 ≤ Real.pi * x ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg x)
    have h : -Real.pi * x ^ 2 ≤ 0 := by
      first
        | linarith
        | nlinarith [h0]
    first
      | exact Real.exp_le_one_iff.mpr h
      | exact (Real.exp_le_exp.mpr h).trans_eq Real.exp_zero
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  unfold gauss
  calc (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * x ^ 2) ≤ 2 * 1 :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
    _ = 2 := mul_one 2

/-- `θ` is Lipschitz on the closed disk of radius `2` around `z₀`. -/
theorem thetaI_lipschitz_ball : ∃ M : ℝ, 0 ≤ M ∧ ∀ z w : ℂ, ‖z - zakZeroPt‖ ≤ 2 →
    ‖w - zakZeroPt‖ ≤ 2 → ‖thetaI w - thetaI z‖ ≤ M * ‖w - z‖ := by
  have hcd : ContDiff ℂ 1 thetaI := differentiable_thetaI.contDiff
  have hcont : Continuous (deriv thetaI) := by
    first
      | exact hcd.continuous_deriv le_rfl
      | exact (contDiff_one_iff_deriv.mp hcd).2
  have hbd : ∃ C : ℝ, ∀ x ∈ Metric.closedBall zakZeroPt (2 : ℝ), ‖deriv thetaI x‖ ≤ C := by
    first
      | exact (isCompact_closedBall zakZeroPt (2 : ℝ)).exists_bound_of_continuousOn
          hcont.continuousOn
      | exact ((isCompact_closedBall zakZeroPt (2 : ℝ)).exists_isMaxOn
          ⟨zakZeroPt, Metric.mem_closedBall_self (by norm_num)⟩ hcont.norm.continuousOn).elim
          fun x₀ hx₀ => ⟨‖deriv thetaI x₀‖, fun x hx => isMaxOn_iff.mp hx₀.2 x hx⟩
  obtain ⟨C, hC⟩ := hbd
  refine ⟨max C 0, le_max_right _ _, fun z w hz hw => ?_⟩
  have hzs : z ∈ Metric.closedBall zakZeroPt (2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz
  have hws : w ∈ Metric.closedBall zakZeroPt (2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hw
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => differentiable_thetaI x)
    (fun x hx => (hC x hx).trans (le_max_left _ _)) (convex_closedBall zakZeroPt (2 : ℝ)) hzs hws

/-- The phase of `θ` moves by at most `2 M ‖w − z‖ / c₀` when `‖θ z‖ ≥ c₀ > 0`. -/
theorem norm_ph_thetaI_sub_le {M c₀ : ℝ} {z w : ℂ} (hc₀ : 0 < c₀) (hlow : c₀ ≤ ‖thetaI z‖)
    (hlip : ‖thetaI w - thetaI z‖ ≤ M * ‖w - z‖) :
    ‖ph (thetaI w) - ph (thetaI z)‖ ≤ 2 * M * ‖w - z‖ / c₀ := by
  have hn : 0 < ‖thetaI z‖ := lt_of_lt_of_le hc₀ hlow
  have h1 : ‖ph (thetaI w) - ph (thetaI z)‖ ≤ 2 * ‖thetaI w - thetaI z‖ / ‖thetaI z‖ :=
    norm_ph_sub_ph_le (norm_pos_iff.mp hn)
  have h2 : ‖ph (thetaI w) - ph (thetaI z)‖ * ‖thetaI z‖ ≤ 2 * ‖thetaI w - thetaI z‖ :=
    (le_div_iff₀ hn).mp h1
  have hX := norm_nonneg (ph (thetaI w) - ph (thetaI z))
  have h3 : ‖ph (thetaI w) - ph (thetaI z)‖ * c₀ ≤
      ‖ph (thetaI w) - ph (thetaI z)‖ * ‖thetaI z‖ := mul_le_mul_of_nonneg_left hlow hX
  rw [le_div_iff₀ hc₀]
  nlinarith [h2, h3, hlip]

section Grid

variable {d : ℕ} [NeZero d]

theorem gaussPhase_eq_ph_thetaI (q r : ZMod d) : gaussPhase d q r = ph (thetaI (gridPt q r)) := by
  first
    | exact ph_gaussZak _ _
    | (unfold gaussPhase; rw [ph_gaussZak]; rfl)

/-- The grid lies in the closed disk of radius `2` around `z₀`. -/
theorem norm_gridPt_sub_zakZeroPt_le_two (q r : ZMod d) : ‖gridPt q r - zakZeroPt‖ ≤ 2 :=
  norm_sub_zakZeroPt_le_two (x := (r.val : ℝ) / (d : ℝ)) (y := ((-q).val : ℝ) / (d : ℝ))
    ⟨by positivity, (val_div_lt_one r).le⟩ ⟨by positivity, (val_div_lt_one (-q)).le⟩

/-- Under the linear bound of H7, `‖θ (gridPt q r)‖ ≥ c R / 2` at a site with `ρ ≥ R`. -/
theorem norm_thetaI_gridPt_ge {c R : ℝ} (hc : 0 < c)
    (hlin : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      c * ‖((y : ℂ) - (x : ℂ) * Complex.I) - zakZeroPt‖ ≤ ‖gaussZak x y‖)
    (q r : ZMod d) (hR : R ≤ ‖gridPt q r - zakZeroPt‖) :
    c * R / 2 ≤ ‖thetaI (gridPt q r)‖ := by
  have hx : (r.val : ℝ) / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (val_div_lt_one r).le⟩
  have hy : ((-q).val : ℝ) / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (val_div_lt_one (-q)).le⟩
  have h1 : c * ‖gridPt q r - zakZeroPt‖ ≤
      ‖gaussZak ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ))‖ := hlin _ _ hx hy
  have h2 : ‖gaussZak ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ))‖ ≤
      2 * ‖thetaI (gridPt q r)‖ := by
    rw [gaussZak_eq_gauss_mul_thetaI, norm_mul,
      Complex.norm_of_nonneg (gauss_pos ((r.val : ℝ) / (d : ℝ))).le]
    exact mul_le_mul_of_nonneg_right (gauss_le_two _) (norm_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hR hc.le
  linarith

/-- Away from the `r`-seam, `zakExt d u` at a site and its two forward neighbours is `u`. -/
theorem zakExt_site_succ (u : ZMod d → ZMod d → ℂ) (q r : ZMod d) (hr : r.val + 1 < d) :
    zakExt d u ((q.val : ℤ), (r.val : ℤ)) = u q r ∧
      zakExt d u ((q.val : ℤ), (r.val : ℤ) + 1) = u q (r + 1) ∧
      zakExt d u ((q.val : ℤ) + 1, (r.val : ℤ)) = u (q + 1) r := by
  have er1 : (r.val : ℤ) + 1 = ((r.val + 1 : ℕ) : ℤ) := by
    first | exact (Nat.cast_add_one _).symm | norm_num | (push_cast; ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [zakExt_of_lt u (ZMod.val_lt q) (ZMod.val_lt r)]
    simp only [ZMod.natCast_zmod_val]
  · rw [er1, zakExt_of_lt u (ZMod.val_lt q) hr]
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  · have hdiv : (r.val : ℤ) / (d : ℤ) = 0 :=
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

/-- One site with `q ≠ 0` and `r.val + 1 < d`, where `θ` is `M`-Lipschitz on the disk and
`‖θ (gridPt q r)‖ ≥ c₀`: the two edge terms total at most `(A² + (A + 2π)²) h²`, `A = 2 M / c₀`. -/
theorem outer_site_le {M c₀ A : ℝ} (hc₀ : 0 < c₀) (hA : 2 * M / c₀ = A)
    (hlip : ∀ z w : ℂ, ‖z - zakZeroPt‖ ≤ 2 → ‖w - zakZeroPt‖ ≤ 2 →
      ‖thetaI w - thetaI z‖ ≤ M * ‖w - z‖)
    (q r : ZMod d) (hq : q ≠ 0) (hr : r.val + 1 < d) (hlow : c₀ ≤ ‖thetaI (gridPt q r)‖) :
    ‖zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) -
        zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 +
      ‖mag d (r.val : ℤ) * zakExt d (gaussPhase d) ((q.val : ℤ) + 1, (r.val : ℤ)) -
        zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 ≤
      (A ^ 2 + (A + 2 * Real.pi) ^ 2) * (1 / (d : ℝ)) ^ 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  obtain ⟨u1, u2, u3⟩ := zakExt_site_succ (gaussPhase d) q r hr
  rw [u1, u2, u3, gaussPhase_eq_ph_thetaI q r, gaussPhase_eq_ph_thetaI q (r + 1),
    gaussPhase_eq_ph_thetaI (q + 1) r]
  have hnr : gridPt q (r + 1) - gridPt q r = -(((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [gridPt_add_one_snd q r hr]
    ring
  have hnq : gridPt (q + 1) r - gridPt q r = -((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [gridPt_add_one_fst q r hq]
    ring
  have hnrn : ‖gridPt q (r + 1) - gridPt q r‖ = 1 / (d : ℝ) := by
    rw [hnr, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg h1d.le]
  have hnqn : ‖gridPt (q + 1) r - gridPt q r‖ = 1 / (d : ℝ) := by
    rw [hnq, norm_neg, Complex.norm_of_nonneg h1d.le]
  have eR := norm_ph_thetaI_sub_le hc₀ hlow
    (hlip _ _ (norm_gridPt_sub_zakZeroPt_le_two q r) (norm_gridPt_sub_zakZeroPt_le_two q (r + 1)))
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

end Grid

/-- **I4 (any set of sites).** Under [HZ], for `R > 0` there is `C` such that for every `d`, the two
edge terms of `zakEnergy d (zakExt d (gaussPhase d))` over any set of sites with `R ≤ ρ p`, `p.1 ≠ 0`
and `p.2.val + 1 < d` total at most `C`. -/
theorem gauss_outer_sum_le_of_sites (hz : GaussZeroUnique) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d] (S : Finset (ZMod d × ZMod d)),
      (∀ p ∈ S, R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 ≠ 0 ∧ p.2.val + 1 < d) →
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
    exact outer_site_le (A := 2 * M / (c * R / 2)) hc₀ rfl hlip p.1 p.2 hq hr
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

/-- The sites with `R ≤ ρ p`, `p.1 ≠ 0` and `p.2.val + 1 < d`. -/
def outerSites (d : ℕ) [NeZero d] (R : ℝ) : Finset (ZMod d × ZMod d) :=
  (Finset.univ : Finset (ZMod d × ZMod d)).filter fun p =>
    R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 ≠ 0 ∧ p.2.val + 1 < d

/-- Membership in `outerSites`. -/
theorem mem_outerSites {d : ℕ} [NeZero d] {R : ℝ} {p : ZMod d × ZMod d} :
    p ∈ outerSites d R ↔ R ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ p.1 ≠ 0 ∧ p.2.val + 1 < d := by
  unfold outerSites
  first
    | exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    | simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **I4.** Under [HZ], the two edge terms of `zakEnergy d (zakExt d (gaussPhase d))` summed over the
sites `outerSites d R` (`ρ ≥ R`, away from the seams) total at most a constant `C` depending on `R`. -/
theorem gauss_outer_sum_le (hz : GaussZeroUnique) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d],
      ∑ p ∈ outerSites d R,
        (‖zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
          ‖mag d (p.2.val : ℤ) * zakExt d (gaussPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := gauss_outer_sum_le_of_sites hz hR
  exact ⟨C, fun d _ => hC d (outerSites d R) fun p hp => mem_outerSites.mp hp⟩

end BLT

end

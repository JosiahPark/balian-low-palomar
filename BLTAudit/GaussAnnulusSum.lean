module

public import BLTAudit.Basic
public import BLTAudit.TransferEstimate
public import BLTAudit.VortexShellSums
public import BLTAudit.VortexLatticeSum
public import BLTAudit.GaussPhaseFactor

@[expose] public section

/-!
# I3. The annulus for the Gaussian phase ((U7)–(U10) for `U`, §3.2)

Paper §3.2, (U7): on the sites with `4h ≤ ρ < R` the edges of the Gaussian phase `U` differ from
those of the model phase `V` by `O(h)`, so the squared edges change by `O(h²/ρ + h²)`; with
(U8)–(U10) for `V` (H16dg) this gives the annulus part of (U4) for `U`. Here `h = 1/d`,
`z₀ = zakZeroPt`, `ρ p = ‖gridPt p.1 p.2 − z₀‖`, `annulusSites d R` is the set of the sites with
`4h ≤ ρ p < R` (H16db), `U = gaussPhase d`, `V = vortexPhase d` (H16df), `D = dslope thetaI z₀`,
and the two edge terms of `zakEnergy d ζ` at `p` are
`‖ζ (a, b + 1) − ζ (a, b)‖ ^ 2 + ‖mag d b * ζ (a + 1, b) − ζ (a, b)‖ ^ 2`, `a = p.1.val`,
`b = p.2.val`. Proved here (oddness of `d` is not used):

* `abs_sq_norm_mul_factor_sub_le`: `|‖x β′ − b β‖² − ‖x − b‖²| ≤ ‖β′ − β‖ (2 ‖x − b‖ + ‖β′ − β‖)`
  for `‖β′‖ = 1` and `‖b‖ ≤ 1` (from `abs_sq_sub_sq_le` of G5);
* `vortexPhase_edge_r_le`: the `r`-edge of `V` is at most `2h / ρ` (the `q`-edge is
  `vortexPhase_edge_q_le` of H16dg);
* `gauss_site_error`: for `5 ≤ d`, `4h ≤ ρ ≤ 1/4` and `ρ + h < ρ₀`, where on the disk of radius
  `ρ₀` the factor `ph ∘ D` is unimodular and `L`-Lipschitz (as `ph_dslope_factor_near_zero` of I2
  provides), the two edge terms of `zakExt d U` and of `zakExt d V` at the site differ by at most
  `8 L h² / ρ + (4π L + 2 L²) h²` (`gaussPhase_eq_vortexPhase_mul` of I2, `zakExt_site` and
  `norm_mag_sub_one_le` of H16dg);
* `gauss_annulus_sum`: there are `R₀ > 0` and `C` such that for every `d` and `6/d ≤ R ≤ R₀`, the
  two edge terms of `zakEnergy d (zakExt d (gaussPhase d))` summed over `annulusSites d R` differ
  from `2π log (R d / 4)` by at most `C`; here `R₀ = min (1/4) (ρ₀ / 2)` and
  `C = 150 + 2π log 2 + 800π + 4π² + 800 L + 4π L + 2 L²` with `ρ₀`, `L` of I2 (not explicit).

What this file does NOT prove: the core sites (I1 has them), the sites with `ρ ≥ R` and the seam
edges (I4 and later items), hence not (U4) or (3.3) for the whole array; so [HV₂], [HV], [HU] and
Proposition 3.1 are not proved here, and the file proves nothing toward [HL], Theorem 4.1 or
Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- Changing an edge `x − b` to `x β′ − b β` with `‖β′‖ = 1` and `‖b‖ ≤ 1` changes its square by
at most `‖β′ − β‖ (2 ‖x − b‖ + ‖β′ − β‖)`. -/
theorem abs_sq_norm_mul_factor_sub_le (x b β' β : ℂ) (hβ' : ‖β'‖ = 1) (hb : ‖b‖ ≤ 1) :
    |‖x * β' - b * β‖ ^ 2 - ‖x - b‖ ^ 2| ≤ ‖β' - β‖ * (2 * ‖x - b‖ + ‖β' - β‖) := by
  have e : x * β' - b * β = (x - b) * β' + b * (β' - β) := by ring
  have hn1 : ‖(x - b) * β'‖ = ‖x - b‖ := by rw [norm_mul, hβ', mul_one]
  have hn2 : ‖b * (β' - β)‖ ≤ ‖β' - β‖ := by
    rw [norm_mul]
    calc ‖b‖ * ‖β' - β‖ ≤ 1 * ‖β' - β‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖β' - β‖ := one_mul _
  have h1 : ‖x * β' - b * β‖ ≤ ‖x - b‖ + ‖β' - β‖ := by
    rw [e]
    calc ‖(x - b) * β' + b * (β' - β)‖ ≤ ‖(x - b) * β'‖ + ‖b * (β' - β)‖ := norm_add_le _ _
      _ ≤ ‖x - b‖ + ‖β' - β‖ := by rw [hn1]; linarith
  have h2 : ‖x - b‖ ≤ ‖x * β' - b * β‖ + ‖β' - β‖ := by
    have e2 : (x - b) * β' = (x * β' - b * β) - b * (β' - β) := by ring
    have h := norm_sub_le (x * β' - b * β) (b * (β' - β))
    rw [← e2, hn1] at h
    linarith
  have key := abs_sq_sub_sq_le (norm_nonneg (x - b)) (norm_nonneg (β' - β))
    (norm_nonneg (x * β' - b * β)) h1 h2
  calc |‖x * β' - b * β‖ ^ 2 - ‖x - b‖ ^ 2| ≤ 2 * ‖x - b‖ * ‖β' - β‖ + ‖β' - β‖ ^ 2 := key
    _ = ‖β' - β‖ * (2 * ‖x - b‖ + ‖β' - β‖) := by ring

section Site

variable {d : ℕ} [NeZero d]

/-- The `r`-edge of the model phase: `‖V q (r + 1) − V q r‖ ≤ 2h / ρ` for `r.val + 1 < d`. -/
theorem vortexPhase_edge_r_le (q r : ZMod d) (hr : r.val + 1 < d)
    (hz : gridPt q r - zakZeroPt ≠ 0) :
    ‖vortexPhase d q (r + 1) - vortexPhase d q r‖ ≤
      2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖ := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have e2 : gridPt q (r + 1) - zakZeroPt - (gridPt q r - zakZeroPt) =
      -(((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [gridPt_add_one_snd q r hr]
    ring
  have hn : ‖gridPt q (r + 1) - zakZeroPt - (gridPt q r - zakZeroPt)‖ = 1 / (d : ℝ) := by
    rw [e2, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (one_div_pos.mpr hd).le]
  have key := norm_ph_sub_ph_le (a := gridPt q (r + 1) - zakZeroPt) hz
  rw [hn] at key
  unfold vortexPhase
  exact key

/-- (U7) for the Gaussian phase at one site of the annulus. -/
theorem gauss_site_error (hd5 : 5 ≤ d) {ρ₀ L : ℝ} (hL : 0 ≤ L)
    (hunit : ∀ z : ℂ, ‖z - zakZeroPt‖ < ρ₀ → ‖ph (dslope thetaI zakZeroPt z)‖ = 1)
    (hlip : ∀ z w : ℂ, ‖z - zakZeroPt‖ < ρ₀ → ‖w - zakZeroPt‖ < ρ₀ →
      ‖ph (dslope thetaI zakZeroPt z) - ph (dslope thetaI zakZeroPt w)‖ ≤ L * ‖z - w‖)
    (q r : ZMod d) (h4 : 4 / (d : ℝ) ≤ ‖gridPt q r - zakZeroPt‖)
    (h14 : ‖gridPt q r - zakZeroPt‖ ≤ 1 / 4)
    (hρ₀ : ‖gridPt q r - zakZeroPt‖ + 1 / (d : ℝ) < ρ₀) :
    |(‖zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) -
          zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 +
        ‖mag d (r.val : ℤ) * zakExt d (gaussPhase d) ((q.val : ℤ) + 1, (r.val : ℤ)) -
          zakExt d (gaussPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2) -
      (‖zakExt d (vortexPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) -
          zakExt d (vortexPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 +
        ‖mag d (r.val : ℤ) * zakExt d (vortexPhase d) ((q.val : ℤ) + 1, (r.val : ℤ)) -
          zakExt d (vortexPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2)| ≤
      8 * L * ((1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖) +
        (4 * Real.pi * L + 2 * L ^ 2) * (1 / (d : ℝ)) ^ 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  have hρ : 0 < ‖gridPt q r - zakZeroPt‖ := lt_of_lt_of_le (div_pos (by norm_num) hd) h4
  have hz : gridPt q r - zakZeroPt ≠ 0 := norm_pos_iff.mp hρ
  obtain ⟨hq0, hq, hr⟩ := annulus_site_interior hd5 q r h14
  obtain ⟨u1, u2, u3⟩ := zakExt_site (gaussPhase d) q r hq hr
  obtain ⟨v1, v2, v3⟩ := zakExt_site (vortexPhase d) q r hq hr
  rw [u1, u2, u3, v1, v2, v3, gaussPhase_eq_vortexPhase_mul q r,
    gaussPhase_eq_vortexPhase_mul q (r + 1), gaussPhase_eq_vortexPhase_mul (q + 1) r]
  -- the two neighbours of the site
  have hnq : gridPt (q + 1) r - gridPt q r = -((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [gridPt_add_one_fst q r hq0]
    ring
  have hnr : gridPt q (r + 1) - gridPt q r = -(((1 / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [gridPt_add_one_snd q r hr]
    ring
  have hnqn : ‖gridPt (q + 1) r - gridPt q r‖ = 1 / (d : ℝ) := by
    rw [hnq, norm_neg, Complex.norm_of_nonneg h1d.le]
  have hnrn : ‖gridPt q (r + 1) - gridPt q r‖ = 1 / (d : ℝ) := by
    rw [hnr, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg h1d.le]
  have hin : ∀ w : ℂ, ‖w - gridPt q r‖ = 1 / (d : ℝ) → ‖w - zakZeroPt‖ < ρ₀ := by
    intro w hw
    have e : w - zakZeroPt = (w - gridPt q r) + (gridPt q r - zakZeroPt) := by ring
    have h := norm_add_le (w - gridPt q r) (gridPt q r - zakZeroPt)
    rw [← e, hw] at h
    linarith
  have h0 : ‖gridPt q r - zakZeroPt‖ < ρ₀ := by linarith
  have hq1 := hin _ hnqn
  have hr1 := hin _ hnrn
  -- the factors
  have hβ₁ : ‖ph (dslope thetaI zakZeroPt (gridPt (q + 1) r))‖ = 1 := hunit _ hq1
  have hβ₂ : ‖ph (dslope thetaI zakZeroPt (gridPt q (r + 1)))‖ = 1 := hunit _ hr1
  have hc₁ : ‖ph (dslope thetaI zakZeroPt (gridPt (q + 1) r)) -
      ph (dslope thetaI zakZeroPt (gridPt q r))‖ ≤ L * (1 / (d : ℝ)) := by
    rw [← hnqn]
    exact hlip _ _ hq1 h0
  have hc₂ : ‖ph (dslope thetaI zakZeroPt (gridPt q (r + 1))) -
      ph (dslope thetaI zakZeroPt (gridPt q r))‖ ≤ L * (1 / (d : ℝ)) := by
    rw [← hnrn]
    exact hlip _ _ hr1 h0
  -- the model edges
  have hV : ‖vortexPhase d q r‖ ≤ 1 := by
    unfold vortexPhase
    exact norm_ph_le_one _
  have hV₁ : ‖vortexPhase d (q + 1) r‖ ≤ 1 := by
    unfold vortexPhase
    exact norm_ph_le_one _
  have hA₁ := vortexPhase_edge_q_le hd5 q r h4 h14
  have hA₂ := vortexPhase_edge_r_le q r hr hz
  have hm := norm_mag_sub_one_le (d := d) (ZMod.val_lt r)
  have hmA : ‖mag d (r.val : ℤ) * vortexPhase d (q + 1) r - vortexPhase d q r‖ ≤
      2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖ + 2 * Real.pi * (1 / (d : ℝ)) := by
    have e : mag d (r.val : ℤ) * vortexPhase d (q + 1) r - vortexPhase d q r =
        (vortexPhase d (q + 1) r - vortexPhase d q r) +
          (mag d (r.val : ℤ) - 1) * vortexPhase d (q + 1) r := by ring
    have h := norm_add_le (vortexPhase d (q + 1) r - vortexPhase d q r)
      ((mag d (r.val : ℤ) - 1) * vortexPhase d (q + 1) r)
    rw [← e] at h
    have h' : ‖(mag d (r.val : ℤ) - 1) * vortexPhase d (q + 1) r‖ ≤ ‖mag d (r.val : ℤ) - 1‖ := by
      rw [norm_mul]
      calc ‖mag d (r.val : ℤ) - 1‖ * ‖vortexPhase d (q + 1) r‖
          ≤ ‖mag d (r.val : ℤ) - 1‖ * 1 := mul_le_mul_of_nonneg_left hV₁ (norm_nonneg _)
        _ = ‖mag d (r.val : ℤ) - 1‖ := mul_one _
    linarith
  -- the two edges
  have kr := abs_sq_norm_mul_factor_sub_le (vortexPhase d q (r + 1)) (vortexPhase d q r)
    (ph (dslope thetaI zakZeroPt (gridPt q (r + 1)))) (ph (dslope thetaI zakZeroPt (gridPt q r)))
    hβ₂ hV
  have kq := abs_sq_norm_mul_factor_sub_le (mag d (r.val : ℤ) * vortexPhase d (q + 1) r)
    (vortexPhase d q r) (ph (dslope thetaI zakZeroPt (gridPt (q + 1) r)))
    (ph (dslope thetaI zakZeroPt (gridPt q r))) hβ₁ hV
  have eqm : mag d (r.val : ℤ) * (vortexPhase d (q + 1) r *
        ph (dslope thetaI zakZeroPt (gridPt (q + 1) r))) =
      mag d (r.val : ℤ) * vortexPhase d (q + 1) r *
        ph (dslope thetaI zakZeroPt (gridPt (q + 1) r)) := by ring
  rw [eqm]
  have br : ‖ph (dslope thetaI zakZeroPt (gridPt q (r + 1))) -
        ph (dslope thetaI zakZeroPt (gridPt q r))‖ *
      (2 * ‖vortexPhase d q (r + 1) - vortexPhase d q r‖ +
        ‖ph (dslope thetaI zakZeroPt (gridPt q (r + 1))) -
          ph (dslope thetaI zakZeroPt (gridPt q r))‖) ≤
      L * (1 / (d : ℝ)) *
        (2 * (2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖) + L * (1 / (d : ℝ))) :=
    mul_le_mul hc₂ (by linarith) (by positivity) (mul_nonneg hL h1d.le)
  have bq : ‖ph (dslope thetaI zakZeroPt (gridPt (q + 1) r)) -
        ph (dslope thetaI zakZeroPt (gridPt q r))‖ *
      (2 * ‖mag d (r.val : ℤ) * vortexPhase d (q + 1) r - vortexPhase d q r‖ +
        ‖ph (dslope thetaI zakZeroPt (gridPt (q + 1) r)) -
          ph (dslope thetaI zakZeroPt (gridPt q r))‖) ≤
      L * (1 / (d : ℝ)) *
        (2 * (2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖ + 2 * Real.pi * (1 / (d : ℝ))) +
          L * (1 / (d : ℝ))) :=
    mul_le_mul hc₁ (by linarith) (by positivity) (mul_nonneg hL h1d.le)
  have hfin : L * (1 / (d : ℝ)) *
        (2 * (2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖) + L * (1 / (d : ℝ))) +
      L * (1 / (d : ℝ)) *
        (2 * (2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖ + 2 * Real.pi * (1 / (d : ℝ))) +
          L * (1 / (d : ℝ))) =
      8 * L * ((1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖) +
        (4 * Real.pi * L + 2 * L ^ 2) * (1 / (d : ℝ)) ^ 2 := by ring
  obtain ⟨kr1, kr2⟩ := abs_le.mp kr
  obtain ⟨kq1, kq2⟩ := abs_le.mp kq
  rw [abs_le]
  constructor <;> linarith

end Site

/-- **I3.** The annulus part of (U4) for the Gaussian phase: there are `R₀ > 0` and `C` such that
for every `d` and `6/d ≤ R ≤ R₀` the edge terms of `zakEnergy d (zakExt d (gaussPhase d))` over the
sites `4h ≤ ρ < R` are within `C` of `2π log (R / (4h))`, `h = 1/d`. -/
theorem gauss_annulus_sum :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ C : ℝ, ∀ (d : ℕ) [NeZero d] (R : ℝ), 6 / (d : ℝ) ≤ R → R ≤ R₀ →
      |(∑ p ∈ annulusSites d R,
          (‖zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
              zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
            ‖mag d (p.2.val : ℤ) * zakExt d (gaussPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
              zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2)) -
          2 * Real.pi * Real.log (R * (d : ℝ) / 4)| ≤ C := by
  obtain ⟨ρ₀, hρ₀, L, hL, hunit, hlip⟩ := ph_dslope_factor_near_zero
  refine ⟨min (1 / 4) (ρ₀ / 2), lt_min (by norm_num) (half_pos hρ₀),
    150 + 2 * Real.pi * Real.log 2 + 800 * Real.pi + 4 * Real.pi ^ 2 +
      (800 * L + (4 * Real.pi * L + 2 * L ^ 2)), ?_⟩
  intro d _ R hR6 hR
  have hR14 : R ≤ 1 / 4 := hR.trans (min_le_left _ _)
  have hRρ : R ≤ ρ₀ / 2 := hR.trans (min_le_right _ _)
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h6 : (6 : ℝ) ≤ 1 / 4 * (d : ℝ) := (div_le_iff₀ hd).mp (hR6.trans hR14)
  have hd5R : (5 : ℝ) ≤ (d : ℝ) := by linarith
  have hd5 : 5 ≤ d := by exact_mod_cast hd5R
  have hh : 1 / (d : ℝ) ≤ R / 6 := by
    have e : 1 / (d : ℝ) = 6 / (d : ℝ) / 6 := by ring
    rw [e]
    linarith
  have hsite : ∀ p ∈ annulusSites d R,
      |(‖zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
          ‖mag d (p.2.val : ℤ) * zakExt d (gaussPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
            zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) -
        (‖zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
            zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
          ‖mag d (p.2.val : ℤ) * zakExt d (vortexPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
            zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2)| ≤
        8 * L * ((1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖) +
          (4 * Real.pi * L + 2 * L ^ 2) * (1 / (d : ℝ)) ^ 2 := by
    intro p hp
    obtain ⟨h4, hpR⟩ := mem_annulusSites.mp hp
    exact gauss_site_error hd5 hL hunit hlip p.1 p.2 h4 (hpR.le.trans hR14) (by linarith)
  have hinv := sum_gridPt_inv_le (annulusSites d R) (fun p hp => (mem_annulusSites.mp hp).1)
  have hn : (1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2 = 1 := by
    first | (rw [← mul_pow, one_div_mul_cancel hd.ne', one_pow]) | field_simp
  have hbn : (4 * Real.pi * L + 2 * L ^ 2) * (1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2 =
      4 * Real.pi * L + 2 * L ^ 2 := by
    have e : (4 * Real.pi * L + 2 * L ^ 2) * (1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2 =
        (4 * Real.pi * L + 2 * L ^ 2) * ((1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2) := by ring
    rw [e, hn, mul_one]
  exact abs_sum_sub_le_of_magnetic (annulusSites d R)
    (fun p : ZMod d × ZMod d =>
      ‖zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
          zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
        ‖mag d (p.2.val : ℤ) * zakExt d (gaussPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
          zakExt d (gaussPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2)
    (fun p : ZMod d × ZMod d =>
      ‖zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
          zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
        ‖mag d (p.2.val : ℤ) * zakExt d (vortexPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
          zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖)
    hsite (by linarith) (mul_nonneg (by nlinarith [Real.pi_pos, sq_nonneg L]) (sq_nonneg _)) hinv
    (card_annulusSites_le R) (vortex_grid_sum hR6 hR14) (by linarith [hbn])

end BLT

end

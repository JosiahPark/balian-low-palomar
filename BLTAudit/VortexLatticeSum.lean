module

public import BLTAudit.Basic
public import BLTAudit.LowerBoundZak
public import BLTAudit.PhasePerturbation
public import BLTAudit.VortexModelSum

@[expose] public section

/-!
# H16dg. The lattice sum of the model vortex with the magnetic factor (§3.2)

The statement `vortex_grid_sum` of H16: the terms of `zakEnergy d (zakExt d (vortexPhase d))` at
the sites of the annulus `4h ≤ ρ p < R` (`h = 1/d`, `ρ p = ‖gridPt p.1 p.2 − z₀‖`, `z₀ = zakZeroPt`,
`annulusSites d R` of H16db, `vortexPhase d q r = ph (gridPt q r − z₀)` of H16df), that is the sum
over `p ∈ annulusSites d R` of
`‖ζ (a, b + 1) − ζ (a, b)‖² + ‖mag d b · ζ (a + 1, b) − ζ (a, b)‖²` with `ζ = zakExt d (vortexPhase d)`,
`a = p.1.val`, `b = p.2.val`, differ from `2π log (R d / 4)` by at most
`150 + 2π log 2 + 800 π + 4 π²`, for `6/d ≤ R ≤ 1/4`. Proved here, for every `d ≥ 1` (oddness of
`d` is not used):

* `abs_sum_sub_le_of_magnetic`: the bookkeeping (site errors `a c p + b`, `∑ c ≤ E`, `#S ≤ n` and
  `|∑ t − M| ≤ δ` give `|∑ T − M| ≤ a E + b n + δ`);
* `card_annulusSites_le`: at most `d²` sites;
* `zakExt_site`: for `q.val + 1 < d` and `r.val + 1 < d`, `zakExt d u` at `(a, b)`, `(a, b + 1)` and
  `(a + 1, b)` is `u q r`, `u q (r + 1)` and `u (q + 1) r` (`zakExt_of_lt` of H4: no seam is met);
* `norm_mag_sub_one_le`: `‖mag d b − 1‖ ≤ 2π h` for `b < d` (Mathlib's
  `Real.norm_exp_I_mul_ofReal_sub_one_le`);
* `abs_sq_norm_mul_sub_le`: `|‖m x − y‖² − ‖x − y‖²| ≤ ‖m − 1‖ (2 ‖x − y‖ + ‖m − 1‖)` for `‖x‖ ≤ 1`;
* `vortexPhase_edge_q_le`: `‖V (q + 1) r − V q r‖ ≤ 2h / ρ` at a site with `4h ≤ ρ ≤ 1/4`
  (`norm_ph_sub_ph_le` of H11, `gridPt_add_one_fst` of H16df);
* `vortex_magnetic_site`: at such a site the two terms of `ζ` differ from the two unmagnetized
  terms of H16df by at most `8π h² / ρ + 4π² h²`;
* `vortex_grid_sum`: the statement above: `8π · 100` from `sum_gridPt_inv_le` of H16de, `4π² h² · d²`
  from the count, and `150 + 2π log 2` from `vortex_model_sum` of H16df.

The constant is not optimized: a numerical check with these exact definitions at
`d = 24, 25, 37, 45, 100, 101, 301` and `R = 6/d, 9/d, 0.1, 0.2, 0.25` (with `6/d ≤ R ≤ 1/4`) gives
a difference in `[−0.13, 1.01]`, and site errors at most `0.25` times the bound of
`vortex_magnetic_site`.

What this file does NOT prove: the comparison of the Gaussian phase `gaussPhase d` with `V` in (U7),
the core sites `ρ < 4h`, the sites with `ρ ≥ R` and the seam edges of the square; so it is a
statement about the model phase only, and (3.3), [HV], [HV₂], [HW], [HU] and Proposition 3.1 (U4)
are not proved here. It proves nothing toward [HL], Theorem 4.1 or Theorem 1.1: H3 and H14 keep
these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- Bookkeeping: site errors `a c p + b`, `∑ c ≤ E`, `#S ≤ n` and `|∑ t − M| ≤ δ` give
`|∑ T − M| ≤ B` for every `B ≥ a E + b n + δ`. -/
theorem abs_sum_sub_le_of_magnetic {ι : Type*} (S : Finset ι) (T t c : ι → ℝ)
    {a b E n M δ B : ℝ} (hsite : ∀ p ∈ S, |T p - t p| ≤ a * c p + b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∑ p ∈ S, c p ≤ E) (hn : (S.card : ℝ) ≤ n) (hmain : |(∑ p ∈ S, t p) - M| ≤ δ)
    (hB : a * E + b * n + δ ≤ B) : |(∑ p ∈ S, T p) - M| ≤ B := by
  have h1 : |∑ p ∈ S, (T p - t p)| ≤ ∑ p ∈ S, |T p - t p| := by
    first
      | exact Finset.abs_sum_le_sum_abs _ _
      | simpa only [Real.norm_eq_abs] using norm_sum_le S (fun p => T p - t p)
  have h2 : ∑ p ∈ S, |T p - t p| ≤ ∑ p ∈ S, (a * c p + b) := Finset.sum_le_sum hsite
  have h3 : ∑ p ∈ S, (a * c p + b) = a * ∑ p ∈ S, c p + (S.card : ℝ) * b := by
    first
      | rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      | simp [Finset.sum_add_distrib, Finset.mul_sum]
  have h4 : a * ∑ p ∈ S, c p ≤ a * E := mul_le_mul_of_nonneg_left hc ha
  have h5 : (S.card : ℝ) * b ≤ n * b := mul_le_mul_of_nonneg_right hn hb
  have e : ∑ p ∈ S, (T p - t p) = (∑ p ∈ S, T p) - ∑ p ∈ S, t p := by
    rw [Finset.sum_sub_distrib]
  rw [e] at h1
  obtain ⟨a1, a2⟩ := abs_le.mp (h1.trans (h2.trans h3.le))
  obtain ⟨b1, b2⟩ := abs_le.mp hmain
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `|‖m x − y‖² − ‖x − y‖²| ≤ ‖m − 1‖ (2 ‖x − y‖ + ‖m − 1‖)` for `‖x‖ ≤ 1`. -/
theorem abs_sq_norm_mul_sub_le (m x y : ℂ) (hx : ‖x‖ ≤ 1) :
    |‖m * x - y‖ ^ 2 - ‖x - y‖ ^ 2| ≤ ‖m - 1‖ * (2 * ‖x - y‖ + ‖m - 1‖) := by
  have hB : ‖(m - 1) * x‖ ≤ ‖m - 1‖ := by
    rw [norm_mul]
    calc ‖m - 1‖ * ‖x‖ ≤ ‖m - 1‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖m - 1‖ := mul_one _
  have e1 : m * x - y = (x - y) + (m - 1) * x := by ring
  have e2 : x - y = (m * x - y) - (m - 1) * x := by ring
  have h1 : ‖m * x - y‖ ≤ ‖x - y‖ + ‖m - 1‖ := by
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)
  have h2 : ‖x - y‖ ≤ ‖m * x - y‖ + ‖m - 1‖ := by
    calc ‖x - y‖ = ‖(m * x - y) - (m - 1) * x‖ := by rw [← e2]
      _ ≤ ‖m * x - y‖ + ‖(m - 1) * x‖ := norm_sub_le _ _
      _ ≤ ‖m * x - y‖ + ‖m - 1‖ := by linarith
  have hA := norm_nonneg (x - y)
  have hC := norm_nonneg (m * x - y)
  have he := norm_nonneg (m - 1)
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg hA hC), mul_nonneg he (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (add_nonneg hA he) hC)]

variable {d : ℕ} [NeZero d]

/-- There are at most `d²` sites in the annulus. -/
theorem card_annulusSites_le (R : ℝ) : ((annulusSites d R).card : ℝ) ≤ (d : ℝ) ^ 2 := by
  have h1 : (annulusSites d R).card ≤ Fintype.card (ZMod d × ZMod d) := Finset.card_le_univ _
  rw [Fintype.card_prod, ZMod.card] at h1
  have h2 : ((annulusSites d R).card : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast h1
  calc ((annulusSites d R).card : ℝ) ≤ ((d * d : ℕ) : ℝ) := h2
    _ = (d : ℝ) ^ 2 := by first | (push_cast; ring) | (rw [Nat.cast_mul]; ring)

/-- Away from the seams, `zakExt d u` at a site and its two forward neighbours is `u`. -/
theorem zakExt_site (u : ZMod d → ZMod d → ℂ) (q r : ZMod d) (hq : q.val + 1 < d)
    (hr : r.val + 1 < d) :
    zakExt d u ((q.val : ℤ), (r.val : ℤ)) = u q r ∧
      zakExt d u ((q.val : ℤ), (r.val : ℤ) + 1) = u q (r + 1) ∧
      zakExt d u ((q.val : ℤ) + 1, (r.val : ℤ)) = u (q + 1) r := by
  have er1 : (r.val : ℤ) + 1 = ((r.val + 1 : ℕ) : ℤ) := by
    first | exact (Nat.cast_add_one _).symm | norm_num | (push_cast; ring)
  have eq1 : (q.val : ℤ) + 1 = ((q.val + 1 : ℕ) : ℤ) := by
    first | exact (Nat.cast_add_one _).symm | norm_num | (push_cast; ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [zakExt_of_lt u (ZMod.val_lt q) (ZMod.val_lt r)]
    simp only [ZMod.natCast_zmod_val]
  · rw [er1, zakExt_of_lt u (ZMod.val_lt q) hr]
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  · rw [eq1, zakExt_of_lt u hq (ZMod.val_lt r)]
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

/-- The magnetic factor is close to `1`: `‖mag d b − 1‖ ≤ 2π / d` for `b < d`. -/
theorem norm_mag_sub_one_le {b : ℕ} (hb : b < d) :
    ‖mag d (b : ℤ) - 1‖ ≤ 2 * Real.pi * (1 / (d : ℝ)) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hbR : (b : ℝ) ≤ (d : ℝ) := by exact_mod_cast hb.le
  have hx0 : 0 ≤ 2 * Real.pi * (b : ℝ) / (d : ℝ) ^ 2 := by positivity
  have e : mag d (b : ℤ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (b : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ)) := by
    unfold mag
    congr 1
    push_cast
    ring
  have key : ‖Complex.exp (Complex.I * ((2 * Real.pi * (b : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ)) - 1‖ ≤
      ‖(2 * Real.pi * (b : ℝ) / (d : ℝ) ^ 2 : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs, abs_of_nonneg hx0] at key
  rw [e]
  refine key.trans ?_
  have hbd : (b : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd).mpr hbR
  have ex : 2 * Real.pi * (b : ℝ) / (d : ℝ) ^ 2 =
      (2 * Real.pi * (1 / (d : ℝ))) * ((b : ℝ) / (d : ℝ)) := by
    first | ring | field_simp | (field_simp; ring)
  rw [ex]
  calc (2 * Real.pi * (1 / (d : ℝ))) * ((b : ℝ) / (d : ℝ))
      ≤ (2 * Real.pi * (1 / (d : ℝ))) * 1 := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 2 * Real.pi * (1 / (d : ℝ)) := mul_one _

/-- The `q`-edge of the model phase at a site with `4h ≤ ρ ≤ 1/4` is at most `2h / ρ`. -/
theorem vortexPhase_edge_q_le (hd5 : 5 ≤ d) (q r : ZMod d)
    (h4 : 4 / (d : ℝ) ≤ ‖gridPt q r - zakZeroPt‖) (h14 : ‖gridPt q r - zakZeroPt‖ ≤ 1 / 4) :
    ‖vortexPhase d (q + 1) r - vortexPhase d q r‖ ≤
      2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖ := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hρ : 0 < ‖gridPt q r - zakZeroPt‖ := lt_of_lt_of_le (div_pos (by norm_num) hd) h4
  have hz : gridPt q r - zakZeroPt ≠ 0 := norm_pos_iff.mp hρ
  obtain ⟨hq0, -, -⟩ := annulus_site_interior hd5 q r h14
  have e2 : gridPt (q + 1) r - zakZeroPt - (gridPt q r - zakZeroPt) =
      -((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [gridPt_add_one_fst q r hq0]
    ring
  have hn : ‖gridPt (q + 1) r - zakZeroPt - (gridPt q r - zakZeroPt)‖ = 1 / (d : ℝ) := by
    rw [e2, norm_neg, Complex.norm_of_nonneg (one_div_pos.mpr hd).le]
  have key := norm_ph_sub_ph_le (a := gridPt (q + 1) r - zakZeroPt) hz
  rw [hn] at key
  unfold vortexPhase
  exact key

/-- At a site with `4h ≤ ρ ≤ 1/4`, the magnetic factor and the gauge of `zakExt` change the two
forward edge terms of the model phase by at most `8π h² / ρ + 4π² h²`. -/
theorem vortex_magnetic_site (hd5 : 5 ≤ d) (q r : ZMod d)
    (h4 : 4 / (d : ℝ) ≤ ‖gridPt q r - zakZeroPt‖) (h14 : ‖gridPt q r - zakZeroPt‖ ≤ 1 / 4) :
    |(‖zakExt d (vortexPhase d) ((q.val : ℤ), (r.val : ℤ) + 1) -
          zakExt d (vortexPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2 +
        ‖mag d (r.val : ℤ) * zakExt d (vortexPhase d) ((q.val : ℤ) + 1, (r.val : ℤ)) -
          zakExt d (vortexPhase d) ((q.val : ℤ), (r.val : ℤ))‖ ^ 2) -
      (‖vortexPhase d q (r + 1) - vortexPhase d q r‖ ^ 2 +
        ‖vortexPhase d (q + 1) r - vortexPhase d q r‖ ^ 2)| ≤
      8 * Real.pi * ((1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖) +
        4 * Real.pi ^ 2 * (1 / (d : ℝ)) ^ 2 := by
  obtain ⟨-, hq, hr⟩ := annulus_site_interior hd5 q r h14
  obtain ⟨z1, z2, z3⟩ := zakExt_site (vortexPhase d) q r hq hr
  rw [z1, z2, z3]
  have e : ∀ X C2 A2 : ℝ, (X + C2) - (X + A2) = C2 - A2 := fun _ _ _ => by ring
  rw [e]
  have hx : ‖vortexPhase d (q + 1) r‖ ≤ 1 := by
    first | exact norm_ph_le_one _ | (unfold vortexPhase; exact norm_ph_le_one _)
  have key := abs_sq_norm_mul_sub_le (mag d (r.val : ℤ)) (vortexPhase d (q + 1) r)
    (vortexPhase d q r) hx
  have hm := norm_mag_sub_one_le (d := d) (ZMod.val_lt r)
  have hA := vortexPhase_edge_q_le hd5 q r h4 h14
  refine key.trans ?_
  calc ‖mag d (r.val : ℤ) - 1‖ *
        (2 * ‖vortexPhase d (q + 1) r - vortexPhase d q r‖ + ‖mag d (r.val : ℤ) - 1‖)
      ≤ (2 * Real.pi * (1 / (d : ℝ))) *
        (2 * (2 * (1 / (d : ℝ)) / ‖gridPt q r - zakZeroPt‖) + 2 * Real.pi * (1 / (d : ℝ))) := by
        refine mul_le_mul hm ?_ ?_ ?_
        · linarith
        · positivity
        · positivity
    _ = 8 * Real.pi * ((1 / (d : ℝ)) ^ 2 / ‖gridPt q r - zakZeroPt‖) +
        4 * Real.pi ^ 2 * (1 / (d : ℝ)) ^ 2 := by ring

/-- **H16dg, `vortex_grid_sum`.** For `6h ≤ R ≤ 1/4`, `h = 1/d`, the terms of
`zakEnergy d (zakExt d (vortexPhase d))` at the sites `4h ≤ ρ p < R` are within
`150 + 2π log 2 + 800π + 4π²` of `2π log (R / (4h))`. A statement about the model phase `V` only. -/
theorem vortex_grid_sum {R : ℝ} (hR6 : 6 / (d : ℝ) ≤ R) (hR : R ≤ 1 / 4) :
    |(∑ p ∈ annulusSites d R,
        (‖zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
            zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
          ‖mag d (p.2.val : ℤ) * zakExt d (vortexPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
            zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2)) -
        2 * Real.pi * Real.log (R * (d : ℝ) / 4)| ≤
      150 + 2 * Real.pi * Real.log 2 + 800 * Real.pi + 4 * Real.pi ^ 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h6 : (6 : ℝ) ≤ 1 / 4 * (d : ℝ) := (div_le_iff₀ hd).mp (hR6.trans hR)
  have hd5R : (5 : ℝ) ≤ (d : ℝ) := by linarith
  have hd5 : 5 ≤ d := by exact_mod_cast hd5R
  have hsite : ∀ p ∈ annulusSites d R,
      |(‖zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
            zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
          ‖mag d (p.2.val : ℤ) * zakExt d (vortexPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
            zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2) -
        (‖vortexPhase d p.1 (p.2 + 1) - vortexPhase d p.1 p.2‖ ^ 2 +
          ‖vortexPhase d (p.1 + 1) p.2 - vortexPhase d p.1 p.2‖ ^ 2)| ≤
        8 * Real.pi * ((1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖) +
          4 * Real.pi ^ 2 * (1 / (d : ℝ)) ^ 2 := by
    intro p hp
    obtain ⟨h4, hpR⟩ := mem_annulusSites.mp hp
    exact vortex_magnetic_site hd5 p.1 p.2 h4 (hpR.le.trans hR)
  have hinv := sum_gridPt_inv_le (annulusSites d R) (fun p hp => (mem_annulusSites.mp hp).1)
  have hn : (1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2 = 1 := by
    first | (rw [← mul_pow, one_div_mul_cancel hd.ne', one_pow]) | field_simp
  have hbn : 4 * Real.pi ^ 2 * (1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2 = 4 * Real.pi ^ 2 := by
    have e : 4 * Real.pi ^ 2 * (1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2 =
        4 * Real.pi ^ 2 * ((1 / (d : ℝ)) ^ 2 * (d : ℝ) ^ 2) := by ring
    rw [e, hn, mul_one]
  exact abs_sum_sub_le_of_magnetic (annulusSites d R)
    (fun p : ZMod d × ZMod d =>
      ‖zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ) + 1) -
          zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2 +
        ‖mag d (p.2.val : ℤ) * zakExt d (vortexPhase d) ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) -
          zakExt d (vortexPhase d) ((p.1.val : ℤ), (p.2.val : ℤ))‖ ^ 2)
    (fun p : ZMod d × ZMod d => ‖vortexPhase d p.1 (p.2 + 1) - vortexPhase d p.1 p.2‖ ^ 2 +
      ‖vortexPhase d (p.1 + 1) p.2 - vortexPhase d p.1 p.2‖ ^ 2)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖)
    hsite (by positivity) (by positivity) hinv (card_annulusSites_le R)
    (vortex_model_sum hR6 hR) (by linarith [hbn])

end BLT

end

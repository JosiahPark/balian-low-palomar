module

public import BLTAudit.Basic
public import BLTAudit.VortexDyadicSum
public import BLTAudit.AnnulusIntegral
public import BLTAudit.GridSquareUnion
public import BLTAudit.GridSquareCover

@[expose] public section

/-!
# H16dc. The singular Riemann sum (U10) (§3.2)

Paper §3.2, (U10): `∑ h² / r_{m,n}² = 2π log (R / (4h)) + O(1)` over the grid points with
`4h ≤ r_{m,n} < R`. Here `h = 1/d`, `gridPt` is the grid point of H16a, `z₀ = zakZeroPt`,
`ρ p = ‖gridPt p.1 p.2 − z₀‖`, `Q p = gridSquare (gridPt p.1 p.2 − z₀) (1/d)` (G4) and
`annulusSites d R` is the finset of the grid indices `p` with `4/d ≤ ρ p < R` (H16db). Proved:

* `sum_annulusSites_inv_sq`: for `6/d ≤ R` and `R ≤ 1/4`,
  `|∑ p ∈ annulusSites d R, h² / ρ p ² − 2π log (R d / 4)| ≤ 50 + 2π log 2` (`R d / 4 = R/(4h)`).
  This is item H16dc, as stated: (U10) with the explicit constant `50 + 2π log 2` for its `O(1)`.
  The hypotheses force `24 ≤ d`; oddness of `d` is not used.

Steps:

* `natCast_le_two_pow` (`n ≤ 2^n`) and `annulusSites_dyadic`: for `R ≤ 4` the sites satisfy
  `4/d ≤ ρ p < 2^d · 4/d`, so `sum_gridPt_annulus_cell_error_le` of H16b applies with `K = d`:
  the cell errors `|∫_{Q p} ‖w‖⁻² − h² / ρ p ²|` sum to at most `50`;
* `setIntegral_inv_sq_mono`: `∫_s ‖w‖⁻² ≤ ∫_t ‖w‖⁻²` for `s ⊆ t` and `‖w‖⁻²` integrable on `t`;
* `sum_setIntegral_annulusSites_bounds`: the integrals over the squares sum to the integral over
  their union (H16da), which lies between the integrals over `5h ≤ ‖w‖ < R − h` and over
  `3h ≤ ‖w‖ < R + h` (H16db), that is between `2π log ((R − h)/(5h))` and
  `2π log ((R + h)/(3h))` (H16c);
* `annulus_log_bounds`: for `6h ≤ R` both are within `2π log 2` of `2π log (R d / 4)`
  (`(R + h)/(3h) ≤ 2 · R d / 4` and `(R d / 4)/2 ≤ (R − h)/(5h)`);
* `abs_sum_sub_le_of_cells`: the bookkeeping of the three estimates.

The constant is not optimized: in the numerical check recorded under H16d in ROADMAP.md the
difference lies in `[−0.19, −0.10]`.

What this file does NOT prove: (U7)–(U9) (the model phase does not occur here); the unmagnetized
model sum (H16df); the statement `vortex_grid_sum` of roadmap item H16 (H16dg); (3.3), [HV],
[HV₂] and [HW]. It proves nothing toward [HL], and neither [HU], Proposition 3.1 (U4),
Theorem 4.1 nor Theorem 1.1: F4, H3 and H14 keep their named hypotheses.
-/

noncomputable section

open MeasureTheory

namespace BLT

/-- `n ≤ 2^n` in `ℝ`. -/
theorem natCast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 := one_le_two_pow_real n
    first
      | (rw [pow_succ, Nat.cast_add, Nat.cast_one]; linarith)
      | (rw [pow_succ]; push_cast; linarith)

/-- The set integral of `w ↦ (‖w‖²)⁻¹` is monotone in the set. -/
theorem setIntegral_inv_sq_mono {s t : Set ℂ} (hst : s ⊆ t)
    (ht : IntegrableOn (fun w : ℂ => (‖w‖ ^ 2)⁻¹) t volume) :
    ∫ w in s, (‖w‖ ^ 2)⁻¹ ≤ ∫ w in t, (‖w‖ ^ 2)⁻¹ := by
  have hnn : ∀ w : ℂ, (0 : ℝ) ≤ (‖w‖ ^ 2)⁻¹ := fun w => inv_nonneg.mpr (sq_nonneg _)
  first
    | exact setIntegral_mono_set ht (Filter.Eventually.of_forall hnn) hst.eventuallyLE
    | exact setIntegral_mono_set ht (Filter.Eventually.of_forall hnn)
        (Filter.Eventually.of_forall hst)
    | exact integral_mono_measure (Measure.restrict_mono hst le_rfl)
        (Filter.Eventually.of_forall hnn) ht

/-- Bookkeeping: if the cell errors `|J p − t p|` sum to at most `E` and `∑ J` lies in `[lo, hi]`
with `M − δ ≤ lo` and `hi ≤ M + δ`, then `|∑ t − M| ≤ E + δ`. -/
theorem abs_sum_sub_le_of_cells {ι : Type*} (S : Finset ι) (J t : ι → ℝ) {E lo hi M δ : ℝ}
    (herr : ∑ p ∈ S, |J p - t p| ≤ E) (hlo : lo ≤ ∑ p ∈ S, J p) (hhi : ∑ p ∈ S, J p ≤ hi)
    (hlo' : M - δ ≤ lo) (hhi' : hi ≤ M + δ) : |(∑ p ∈ S, t p) - M| ≤ E + δ := by
  have h1 : |∑ p ∈ S, (J p - t p)| ≤ ∑ p ∈ S, |J p - t p| := by
    first
      | exact Finset.abs_sum_le_sum_abs _ _
      | simpa only [Real.norm_eq_abs] using norm_sum_le S (fun p => J p - t p)
  have e : ∑ p ∈ S, (J p - t p) = (∑ p ∈ S, J p) - ∑ p ∈ S, t p := by
    rw [Finset.sum_sub_distrib]
  rw [e] at h1
  obtain ⟨a1, a2⟩ := abs_le.mp (h1.trans herr)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {d : ℕ} [NeZero d]

/-- For `R ≤ 4` the sites of the annulus satisfy the hypothesis of H16b with `K = d`. -/
theorem annulusSites_dyadic {R : ℝ} (hR : R ≤ 4) :
    ∀ p ∈ annulusSites d R, 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
      ‖gridPt p.1 p.2 - zakZeroPt‖ < 2 ^ d * (4 / (d : ℝ)) := by
  intro p hp
  obtain ⟨h4, hpR⟩ := mem_annulusSites.mp hp
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 : (d : ℝ) * (4 / (d : ℝ)) ≤ 2 ^ d * (4 / (d : ℝ)) :=
    mul_le_mul_of_nonneg_right (natCast_le_two_pow d) (div_nonneg (by norm_num) hd.le)
  have h2 : (d : ℝ) * (4 / (d : ℝ)) = 4 := by
    first
      | rw [mul_comm, div_mul_cancel₀ (4 : ℝ) hd.ne']
      | field_simp
  exact ⟨h4, lt_of_lt_of_le hpR (hR.trans (h2.symm.le.trans h1))⟩

/-- For `6h ≤ R`, `h = 1/d`: `2π log ((R − h)/(5h))` and `2π log ((R + h)/(3h))` are within
`2π log 2` of `2π log (R d / 4)`, from below and from above. -/
theorem annulus_log_bounds {R : ℝ} (hR6 : 6 / (d : ℝ) ≤ R) :
    2 * Real.pi * Real.log (R * (d : ℝ) / 4) - 2 * Real.pi * Real.log 2 ≤
        2 * Real.pi * Real.log ((R - 1 / (d : ℝ)) / (5 / (d : ℝ))) ∧
      2 * Real.pi * Real.log ((R + 1 / (d : ℝ)) / (3 / (d : ℝ))) ≤
        2 * Real.pi * Real.log (R * (d : ℝ) / 4) + 2 * Real.pi * Real.log 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  have hdd : (d : ℝ) * (1 / (d : ℝ)) = 1 := by
    first
      | exact mul_one_div_cancel hd.ne'
      | rw [mul_one_div, div_self hd.ne']
      | field_simp
  have e6 : 6 / (d : ℝ) = 6 * (1 / (d : ℝ)) := by ring
  have h3 : 0 < 3 / (d : ℝ) := div_pos (by norm_num) hd
  have h5 : 0 < 5 / (d : ℝ) := div_pos (by norm_num) hd
  have hR0 : 0 < R := lt_of_lt_of_le (div_pos (by norm_num) hd) hR6
  have hX : 0 < R * (d : ℝ) / 4 := div_pos (mul_pos hR0 hd) (by norm_num)
  have hX2 : 0 < R * (d : ℝ) / 4 / 2 := div_pos hX (by norm_num)
  have h2pi : 0 ≤ 2 * Real.pi := (mul_pos two_pos Real.pi_pos).le
  have eU : R * (d : ℝ) / 4 * 2 * (3 / (d : ℝ)) = 3 / 2 * R := by
    linear_combination (3 / 2 * R) * hdd
  have hU : (R + 1 / (d : ℝ)) / (3 / (d : ℝ)) ≤ R * (d : ℝ) / 4 * 2 := by
    rw [div_le_iff₀ h3, eU]
    linarith
  have eL : R * (d : ℝ) / 4 / 2 * (5 / (d : ℝ)) = 5 / 8 * R := by
    linear_combination (5 / 8 * R) * hdd
  have hL : R * (d : ℝ) / 4 / 2 ≤ (R - 1 / (d : ℝ)) / (5 / (d : ℝ)) := by
    rw [le_div_iff₀ h5, eL]
    linarith
  have hlogU : Real.log ((R + 1 / (d : ℝ)) / (3 / (d : ℝ))) ≤
      Real.log (R * (d : ℝ) / 4) + Real.log 2 := by
    rw [← Real.log_mul hX.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (div_pos (by linarith) h3) hU
  have hlogL : Real.log (R * (d : ℝ) / 4) - Real.log 2 ≤
      Real.log ((R - 1 / (d : ℝ)) / (5 / (d : ℝ))) := by
    rw [← Real.log_div hX.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log hX2 hL
  have e1 : 2 * Real.pi * (Real.log (R * (d : ℝ) / 4) - Real.log 2) =
      2 * Real.pi * Real.log (R * (d : ℝ) / 4) - 2 * Real.pi * Real.log 2 := by ring
  have e2 : 2 * Real.pi * (Real.log (R * (d : ℝ) / 4) + Real.log 2) =
      2 * Real.pi * Real.log (R * (d : ℝ) / 4) + 2 * Real.pi * Real.log 2 := by ring
  exact ⟨e1.symm.le.trans (mul_le_mul_of_nonneg_left hlogL h2pi),
    (mul_le_mul_of_nonneg_left hlogU h2pi).trans e2.le⟩

/-- The integrals of `‖w‖⁻²` over the squares of the sites `4h ≤ ρ p < R` sum to a number between
the integrals over the annuli `5h ≤ ‖w‖ < R − h` and `3h ≤ ‖w‖ < R + h` (H16da, H16db, H16c). -/
theorem sum_setIntegral_annulusSites_bounds {R : ℝ} (hR6 : 6 / (d : ℝ) ≤ R) (hR : R ≤ 1 / 4) :
    2 * Real.pi * Real.log ((R - 1 / (d : ℝ)) / (5 / (d : ℝ))) ≤
        (∑ p ∈ annulusSites d R,
          ∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹) ∧
      (∑ p ∈ annulusSites d R,
          ∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹) ≤
        2 * Real.pi * Real.log ((R + 1 / (d : ℝ)) / (3 / (d : ℝ))) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  have h6 : (6 : ℝ) ≤ 1 / 4 * (d : ℝ) := (div_le_iff₀ hd).mp (hR6.trans hR)
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by linarith
  have hd3 : 3 ≤ d := by exact_mod_cast hd3R
  have e3 : 3 / (d : ℝ) = 3 * (1 / (d : ℝ)) := by ring
  have e5 : 5 / (d : ℝ) = 5 * (1 / (d : ℝ)) := by ring
  have e6 : 6 / (d : ℝ) = 6 * (1 / (d : ℝ)) := by ring
  have h3pos : 0 < 3 / (d : ℝ) := div_pos (by norm_num) hd
  have h5pos : 0 < 5 / (d : ℝ) := div_pos (by norm_num) hd
  have h5R : 5 / (d : ℝ) ≤ R - 1 / (d : ℝ) := by linarith
  have h3R : 3 / (d : ℝ) ≤ R + 1 / (d : ℝ) := by linarith
  have hBint := integrableOn_inv_sq_annulus (R + 1 / (d : ℝ)) h3pos
  have hsubB := biUnion_gridSquare_subset_annulus (d := d) R
  have hsubA := annulus_subset_biUnion_gridSquare hd3 hR
  have hunion := setIntegral_biUnion_gridSquare_inv_sq (annulusSites d R)
    (fun p hp => (mem_annulusSites.mp hp).1)
  have hUB := setIntegral_inv_sq_mono hsubB hBint
  have hAU := setIntegral_inv_sq_mono hsubA
    (by first | exact hBint.mono_set hsubB | exact hBint.mono hsubB le_rfl)
  exact ⟨(integral_inv_sq_annulus h5pos h5R).symm.le.trans (hAU.trans hunion.le),
    hunion.symm.le.trans (hUB.trans (integral_inv_sq_annulus h3pos h3R).le)⟩

/-- **H16dc, the singular Riemann sum (U10).** For `6h ≤ R ≤ 1/4`, `h = 1/d`, the sum of
`h² / ρ p ²` over the sites `4h ≤ ρ p < R` is within `50 + 2π log 2` of `2π log (R / (4h))`. -/
theorem sum_annulusSites_inv_sq {R : ℝ} (hR6 : 6 / (d : ℝ) ≤ R) (hR : R ≤ 1 / 4) :
    |(∑ p ∈ annulusSites d R, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2) -
        2 * Real.pi * Real.log (R * (d : ℝ) / 4)| ≤ 50 + 2 * Real.pi * Real.log 2 := by
  have herr := sum_gridPt_annulus_cell_error_le d (annulusSites d R)
    (annulusSites_dyadic (by linarith : R ≤ 4))
  obtain ⟨hlo, hhi⟩ := sum_setIntegral_annulusSites_bounds hR6 hR
  obtain ⟨hlo', hhi'⟩ := annulus_log_bounds hR6
  exact abs_sum_sub_le_of_cells (annulusSites d R)
    (fun p : ZMod d × ZMod d =>
      ∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2)
    herr hlo hhi hlo' hhi'

end BLT

end

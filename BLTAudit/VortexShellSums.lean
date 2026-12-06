module

public import BLTAudit.Basic
public import BLTAudit.VortexDyadicSum
public import BLTAudit.PhaseL2FromPointwise

@[expose] public section

/-!
# H16de. Two more sums over the dyadic shells around the Gaussian Zak zero (§3.2)

Paper §3.2, after (U7) and at (U8): the per-site errors `C h³ / r³` of (U8), and the terms
`C h² / r` that the magnetic factor adds in (U7), are summed over the shells `ρ_k ≤ r < 2 ρ_k`,
`ρ_k = 2^k · 4h`: a shell has at most `C (ρ_k / h)²` sites, so it contributes
`C h / ρ_k = C 2^{-k}` to the first sum and `C ρ_k` to the second, and `∑ ρ_k = O(R)`. Here
`h = 1/d`, `ρ p = ‖gridPt p.1 p.2 − zakZeroPt‖` with `gridPt` of H16a, and `4h` is written
`4 / d`. Proved here, for every `d ≥ 1` (oddness of `d` is not used):

* `shell_radius_mul_eq`: `t * (4 / D) * D = 4 * t` for `D ≠ 0` (the product `σ d` at the shell
  radius `σ = 2^k · 4/d`);
* `shell_cube_const_eq`: `25 (σ D)² · (1/D)³ / σ³ = (1/4) · 25 / t` at `σ = t · 4/D`;
* `shell_inv_const_eq`: `25 (σ D)² · (1/D)² / σ = (100 / D) · t` at `σ = t · 4/D`;
* `sum_range_quarter_div_two_pow_le`: `∑_{k<K} (1/4) · 25 / 2^k ≤ 25/2`;
* `sum_range_mul_two_pow`: `∑_{k<K} c · 2^k = c (2^K − 1)`;
* `sum_gridPt_annulus_cube_le`: for `K : ℕ` and a finite set `S` of grid indices with
  `4/d ≤ ρ p < 2^K · 4/d` on `S` (as in H16b), `∑_{p ∈ S} h³ / ρ p ³ ≤ 25/2`, uniformly in `d`,
  `K` and `S`: the sum of the errors of (U8);
* `sum_gridPt_inv_le`: for a finite set `S` of grid indices with `4/d ≤ ρ p` on `S`,
  `∑_{p ∈ S} h² / ρ p ≤ 100`, uniformly in `d` and `S` (with `K = Nat.log 2 d`, so that
  `2^K ≤ d < 2^(K+1)`, and `norm_gridPt_sub_lt_one` of H17): the paper's "`C ρ_k`, and
  `∑ ρ_k = O(R)`", with the whole grid in place of the disk of radius `R`.

The constants `25/2` and `100` are not optimized.

What this file does NOT prove: (U7), (U8) or (U9) at any site (H16dd has (U8) and (U9) for the
model phase at one site); that the forward neighbours of a grid point are `z − h` and `z − h i`;
the unmagnetized model sum (H16df); the magnetic factor and the statement `vortex_grid_sum`
(H16dg); the comparison of the Gaussian phase with the model phase. It proves nothing toward
[HL], and neither (3.3), [HV], [HV₂], [HW], [HU], Proposition 3.1 (U4), Theorem 4.1 nor
Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- `t * (4 / D) * D = 4 * t` for `D ≠ 0`. -/
theorem shell_radius_mul_eq (t : ℝ) {D : ℝ} (hD : D ≠ 0) : t * (4 / D) * D = 4 * t := by
  rw [mul_assoc, div_mul_cancel₀ (4 : ℝ) hD, mul_comm]

/-- The shell constant of the cubic sum: at `σ = t · 4/D`,
`25 (σ D)² · (1/D)³ / σ³ = (1/4) · 25 / t`. -/
theorem shell_cube_const_eq {t D : ℝ} (ht : t ≠ 0) (hD : D ≠ 0) :
    25 * (t * (4 / D) * D) ^ 2 * ((1 / D) ^ 3 / (t * (4 / D)) ^ 3) = 1 / 4 * (25 / t) := by
  have hC : t * (4 / D) ≠ 0 := mul_ne_zero ht (div_ne_zero (by norm_num) hD)
  have key : 25 / 4 * (t * (4 / D)) ^ 3 = 25 * (4 * t) ^ 2 * (1 / D) ^ 3 * t := by ring
  have h1 : 25 / 4 * (t * (4 / D)) ^ 3 / t = 25 * (4 * t) ^ 2 * (1 / D) ^ 3 :=
    (div_eq_iff ht).mpr key
  have e : 25 / 4 * (t * (4 / D)) ^ 3 / t = 25 / 4 / t * (t * (4 / D)) ^ 3 := by ring
  have h3 : 25 * (4 * t) ^ 2 * (1 / D) ^ 3 / (t * (4 / D)) ^ 3 = 25 / 4 / t :=
    (div_eq_iff (pow_ne_zero 3 hC)).mpr (h1.symm.trans e)
  rw [shell_radius_mul_eq t hD]
  calc 25 * (4 * t) ^ 2 * ((1 / D) ^ 3 / (t * (4 / D)) ^ 3)
      = 25 * (4 * t) ^ 2 * (1 / D) ^ 3 / (t * (4 / D)) ^ 3 := by ring
    _ = 25 / 4 / t := h3
    _ = 1 / 4 * (25 / t) := by ring

/-- The shell constant of the sum of `h² / r`: at `σ = t · 4/D`,
`25 (σ D)² · (1/D)² / σ = (100 / D) · t`. -/
theorem shell_inv_const_eq {t D : ℝ} (ht : t ≠ 0) (hD : D ≠ 0) :
    25 * (t * (4 / D) * D) ^ 2 * ((1 / D) ^ 2 / (t * (4 / D))) = 100 / D * t := by
  have hC : t * (4 / D) ≠ 0 := mul_ne_zero ht (div_ne_zero (by norm_num) hD)
  have key : 25 * (4 * t) ^ 2 * (1 / D) ^ 2 = 100 / D * t * (t * (4 / D)) := by ring
  have h3 : 25 * (4 * t) ^ 2 * (1 / D) ^ 2 / (t * (4 / D)) = 100 / D * t :=
    (div_eq_iff hC).mpr key
  rw [shell_radius_mul_eq t hD]
  calc 25 * (4 * t) ^ 2 * ((1 / D) ^ 2 / (t * (4 / D)))
      = 25 * (4 * t) ^ 2 * (1 / D) ^ 2 / (t * (4 / D)) := by ring
    _ = 100 / D * t := h3

/-- `∑_{k<K} (1/4) · 25 / 2^k ≤ 25/2`: the geometric series of H16b, divided by `4`. -/
theorem sum_range_quarter_div_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) * (25 / 2 ^ k) ≤ 25 / 2 := by
  have e : (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, (25 : ℝ) / 2 ^ k =
      ∑ k ∈ Finset.range K, (1 / 4 : ℝ) * (25 / 2 ^ k) := by
    first
      | exact Finset.mul_sum _ _ _
      | rw [Finset.mul_sum]
      | simp only [Finset.mul_sum]
  have h := sum_range_div_two_pow_le K
  calc ∑ k ∈ Finset.range K, (1 / 4 : ℝ) * (25 / 2 ^ k)
      = (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, (25 : ℝ) / 2 ^ k := e.symm
    _ ≤ 25 / 2 := by linarith

/-- The geometric sum `∑_{k<K} c · 2^k = c (2^K − 1)`. -/
theorem sum_range_mul_two_pow (c : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, c * 2 ^ k = c * (2 ^ K - 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    ring

variable {d : ℕ} [NeZero d]

/-- **The cubic sum over the dyadic shells** (the errors of (U8)). For a finite set `S` of grid
indices with `4h ≤ ‖gridPt − z₀‖ < 2^K · 4h`, `h = 1/d`:
`∑ h³ / ‖gridPt − z₀‖³ ≤ 25/2`. -/
theorem sum_gridPt_annulus_cube_le (K : ℕ) (S : Finset (ZMod d × ZMod d))
    (hS : ∀ p ∈ S, 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
      ‖gridPt p.1 p.2 - zakZeroPt‖ < 2 ^ K * (4 / (d : ℝ))) :
    ∑ p ∈ S, (1 / (d : ℝ)) ^ 3 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 3 ≤ 25 / 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  have e4 : 4 / (d : ℝ) = 4 * (1 / (d : ℝ)) := by ring
  have h4d : (0 : ℝ) < 4 / (d : ℝ) := div_pos (by norm_num) hd
  have h14 : 1 / (d : ℝ) ≤ 4 / (d : ℝ) := by
    rw [e4]
    linarith
  have h3 : (0 : ℝ) ≤ (1 / (d : ℝ)) ^ 3 := pow_nonneg h1d.le 3
  have hshell : ∀ (k : ℕ) (T : Finset (ZMod d × ZMod d)),
      (∀ p ∈ T, 2 ^ k * (4 / (d : ℝ)) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
        ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * (2 ^ k * (4 / (d : ℝ)))) →
      ∑ p ∈ T, (1 / (d : ℝ)) ^ 3 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 3 ≤
        1 / 4 * (25 / 2 ^ k) := by
    intro k T hT
    have hσ : (0 : ℝ) < 2 ^ k * (4 / (d : ℝ)) := mul_pos (by positivity) h4d
    have hsum := sum_gridPt_shell_le T (h14.trans (le_two_pow_mul_self k h4d.le))
      (fun p hp => (hT p hp).2)
      (fun p => (1 / (d : ℝ)) ^ 3 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 3)
      (div_nonneg h3 (pow_nonneg hσ.le 3) :
        (0 : ℝ) ≤ (1 / (d : ℝ)) ^ 3 / (2 ^ k * (4 / (d : ℝ))) ^ 3)
      (fun p hp => div_le_div_of_nonneg_left h3 (pow_pos hσ 3)
        (pow_le_pow_left₀ hσ.le (hT p hp).1 3))
    exact hsum.trans_eq
      (shell_cube_const_eq (t := 2 ^ k) (D := (d : ℝ)) (pow_ne_zero k two_ne_zero) hd.ne')
  exact (sum_le_sum_range_of_dyadic
    (fun p : ZMod d × ZMod d => ‖gridPt p.1 p.2 - zakZeroPt‖)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 3 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 3)
    (4 / (d : ℝ)) (fun k => 1 / 4 * (25 / 2 ^ k)) hshell K S hS).trans
    (sum_range_quarter_div_two_pow_le K)

/-- **The sum of `h² / r` over all sites outside the core** (the magnetic part of (U7)). For a
finite set `S` of grid indices with `4h ≤ ‖gridPt − z₀‖`, `h = 1/d`:
`∑ h² / ‖gridPt − z₀‖ ≤ 100`. -/
theorem sum_gridPt_inv_le (S : Finset (ZMod d × ZMod d))
    (hS : ∀ p ∈ S, 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖) :
    ∑ p ∈ S, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 100 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  have e4 : 4 / (d : ℝ) = 4 * (1 / (d : ℝ)) := by ring
  have h4d : (0 : ℝ) < 4 / (d : ℝ) := div_pos (by norm_num) hd
  have h14 : 1 / (d : ℝ) ≤ 4 / (d : ℝ) := by
    rw [e4]
    linarith
  have h2 : (0 : ℝ) ≤ (1 / (d : ℝ)) ^ 2 := sq_nonneg _
  have hshell : ∀ (k : ℕ) (T : Finset (ZMod d × ZMod d)),
      (∀ p ∈ T, 2 ^ k * (4 / (d : ℝ)) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
        ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * (2 ^ k * (4 / (d : ℝ)))) →
      ∑ p ∈ T, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ≤
        100 / (d : ℝ) * 2 ^ k := by
    intro k T hT
    have hσ : (0 : ℝ) < 2 ^ k * (4 / (d : ℝ)) := mul_pos (by positivity) h4d
    have hsum := sum_gridPt_shell_le T (h14.trans (le_two_pow_mul_self k h4d.le))
      (fun p hp => (hT p hp).2)
      (fun p => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖)
      (div_nonneg h2 hσ.le : (0 : ℝ) ≤ (1 / (d : ℝ)) ^ 2 / (2 ^ k * (4 / (d : ℝ))))
      (fun p hp => div_le_div_of_nonneg_left h2 hσ (hT p hp).1)
    exact hsum.trans_eq
      (shell_inv_const_eq (t := 2 ^ k) (D := (d : ℝ)) (pow_ne_zero k two_ne_zero) hd.ne')
  have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hltR : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by exact_mod_cast hlt
  rw [pow_succ] at hltR
  have hpos : (0 : ℝ) < 2 ^ (Nat.log 2 d) := by positivity
  have hle : (2 : ℝ) ^ (Nat.log 2 d) ≤ (d : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne d)
  have hK : (1 : ℝ) ≤ 2 ^ (Nat.log 2 d) * (4 / (d : ℝ)) := by
    have e : 2 ^ (Nat.log 2 d) * (4 / (d : ℝ)) = 4 * 2 ^ (Nat.log 2 d) / (d : ℝ) := by ring
    rw [e, le_div_iff₀ hd]
    linarith
  have hdy := sum_le_sum_range_of_dyadic
    (fun p : ZMod d × ZMod d => ‖gridPt p.1 p.2 - zakZeroPt‖)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖)
    (4 / (d : ℝ)) (fun k => 100 / (d : ℝ) * 2 ^ k) hshell (Nat.log 2 d) S
    (fun p hp => ⟨hS p hp, lt_of_lt_of_le (norm_gridPt_sub_lt_one p.1 p.2) hK⟩)
  have hgeo := sum_range_mul_two_pow (100 / (d : ℝ)) (Nat.log 2 d)
  have h100 : (0 : ℝ) ≤ 100 / (d : ℝ) := div_nonneg (by norm_num) hd.le
  have hmul : 100 / (d : ℝ) * (2 ^ (Nat.log 2 d) - 1) ≤ 100 / (d : ℝ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) h100
  have ecancel : 100 / (d : ℝ) * (d : ℝ) = 100 := div_mul_cancel₀ (100 : ℝ) hd.ne'
  calc ∑ p ∈ S, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖
      ≤ ∑ k ∈ Finset.range (Nat.log 2 d), 100 / (d : ℝ) * 2 ^ k := hdy
    _ = 100 / (d : ℝ) * (2 ^ (Nat.log 2 d) - 1) := hgeo
    _ ≤ 100 / (d : ℝ) * (d : ℝ) := hmul
    _ = 100 := ecancel

end BLT

end

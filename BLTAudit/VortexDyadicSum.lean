module

public import BLTAudit.Basic
public import BLTAudit.VortexGridSum

@[expose] public section

/-!
# H16b. The sum over the dyadic shells around the Gaussian Zak zero (§3.2)

Paper §3.2, before (U10) and again for (U12): the grid sites with `4h ≤ r < R` are grouped into
the shells `ρ_k ≤ r < 2 ρ_k`, `ρ_k = 2^k · 4h`; each shell contributes `C 2^{-k}` to the cell
errors ("by the same shells", a geometric series, so `O(1)` in all) and `O(1)` to `∑ h² / r²`
(so `O(log d)` in all). Here `h = 1/d`, `r p = ‖gridPt p.1 p.2 − zakZeroPt‖` with `gridPt` of
H16a, and `4h` is written `4 / d`. Proved here, for every `d ≥ 1` (oddness is not used):

* `sum_le_sum_range_of_dyadic`: **dyadic summation**, for any index type: if `∑_T f ≤ c k` on
  every finite set `T` inside the closed shell `2^k ρ₀ ≤ r ≤ 2 · 2^k ρ₀`, then `∑_S f ≤ ∑_{k<K} c k`
  on every finite set `S` with `ρ₀ ≤ r < 2^K ρ₀` (induction on `K`, splitting off the last shell
  with `Finset.filter`);
* `one_le_two_pow_real`, `le_two_pow_mul_self`: `1 ≤ 2^k` and `a ≤ 2^k a` for `0 ≤ a`;
* `shell_cell_const_eq`: the constant of `sum_gridPt_shell_cell_error_le` (H16a) at
  `ρ = 2^k · 4/d` is `100 / (ρ d) = 25 / 2^k`;
* `sum_range_div_two_pow`, `sum_range_div_two_pow_le`: `∑_{k<K} 25 / 2^k = 50 − 50 / 2^K ≤ 50`;
* `sum_gridPt_annulus_cell_error_le`: for a finite set `S` of grid indices with
  `4/d ≤ r p < 2^K · 4/d` on `S`, the cell errors of G4
  `|∫_{square of side h at gridPt − z₀} ‖w‖⁻² − h² / r²|` sum to at most `50`, uniformly in `d`,
  `K` and `S`;
* `sum_gridPt_annulus_inv_sq_le`: for the same `S`, `∑ h² / r² ≤ 25 K`.

What this file does NOT prove: that `K` can be taken of size `log d` for the whole grid (every
grid point has `r < 1`, so `K` with `d ≤ 4 · 2^K` covers it; this and the conversion to
`log d` are left to H17); that the squares of distinct grid points overlap only in null sets;
the strips at the two circles; the value `2π log (R / 4h)` of the annulus integral (H16c);
(U7), (U8), (U9), (U10), (U12); the statement `vortex_grid_sum` of roadmap item H16. It proves
nothing toward [HL], and neither [HV], [HV₂], [HW], [HU], Proposition 3.1 (U4), Theorem 4.1
nor Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

open MeasureTheory

namespace BLT

/-- **Dyadic summation.** If `f` sums to at most `c k` over every finite set inside the closed
shell `2^k ρ₀ ≤ r ≤ 2 · 2^k ρ₀`, then it sums to at most `∑_{k<K} c k` over every finite set
inside `ρ₀ ≤ r < 2^K ρ₀`. -/
theorem sum_le_sum_range_of_dyadic {ι : Type*} (r f : ι → ℝ) (ρ₀ : ℝ) (c : ℕ → ℝ)
    (hshell : ∀ (k : ℕ) (T : Finset ι),
      (∀ p ∈ T, 2 ^ k * ρ₀ ≤ r p ∧ r p ≤ 2 * (2 ^ k * ρ₀)) → ∑ p ∈ T, f p ≤ c k) :
    ∀ (K : ℕ) (S : Finset ι), (∀ p ∈ S, ρ₀ ≤ r p ∧ r p < 2 ^ K * ρ₀) →
      ∑ p ∈ S, f p ≤ ∑ k ∈ Finset.range K, c k := by
  classical
  intro K
  induction K with
  | zero =>
    intro S hS
    rw [Finset.range_zero, Finset.sum_empty]
    refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
    have h := hS p hp
    rw [pow_zero, one_mul] at h
    exact absurd h.2 (not_lt.mpr h.1)
  | succ K ih =>
    intro S hS
    rw [Finset.sum_range_succ,
      ← Finset.sum_filter_add_sum_filter_not S (fun p => r p < 2 ^ K * ρ₀) f]
    refine add_le_add (ih _ ?_) (hshell K _ ?_)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact ⟨(hS p hp'.1).1, hp'.2⟩
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have e : (2 : ℝ) ^ (K + 1) * ρ₀ = 2 * (2 ^ K * ρ₀) := by ring
      exact ⟨not_lt.mp hp'.2, (hS p hp'.1).2.le.trans_eq e⟩

/-- `1 ≤ 2^k` in `ℝ`. -/
theorem one_le_two_pow_real (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    linarith

/-- `a ≤ 2^k a` for `0 ≤ a`. -/
theorem le_two_pow_mul_self (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : a ≤ 2 ^ k * a := by
  have h := mul_le_mul_of_nonneg_right (one_le_two_pow_real k) ha
  rwa [one_mul] at h

/-- The geometric series of the shell errors: `∑_{k<K} 25 / 2^k = 50 − 50 / 2^K`. -/
theorem sum_range_div_two_pow (K : ℕ) :
    ∑ k ∈ Finset.range K, (25 : ℝ) / 2 ^ k = 50 - 50 / 2 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    have h2 : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
    have h2' : (2 : ℝ) ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) two_ne_zero
    have e : (50 : ℝ) / 2 ^ (K + 1) = 25 / 2 ^ K := by
      first
        | (rw [div_eq_div_iff h2' h2]; ring1)
        | ring1
        | (rw [pow_succ]; field_simp; ring1)
        | (rw [pow_succ]; field_simp; done)
        | (field_simp; ring)
    rw [Finset.sum_range_succ, ih, e]
    ring

/-- Hence `∑_{k<K} 25 / 2^k ≤ 50` for every `K`. -/
theorem sum_range_div_two_pow_le (K : ℕ) : ∑ k ∈ Finset.range K, (25 : ℝ) / 2 ^ k ≤ 50 := by
  have h : (0 : ℝ) ≤ 50 / 2 ^ K := by positivity
  rw [sum_range_div_two_pow]
  linarith

variable {d : ℕ} [NeZero d]

/-- The constant of `sum_gridPt_shell_cell_error_le` at `ρ = 2^k · 4/d`:
`100 / (ρ d) = 25 / 2^k`. -/
theorem shell_cell_const_eq (k : ℕ) :
    100 / (2 ^ k * (4 / (d : ℝ)) * (d : ℝ)) = 25 / 2 ^ k := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h4 : (4 : ℝ) * 2 ^ k ≠ 0 := mul_ne_zero (by norm_num) h2
  have e1 : 2 ^ k * (4 / (d : ℝ)) * (d : ℝ) = 4 * 2 ^ k := by
    rw [mul_assoc, div_mul_cancel₀ (4 : ℝ) hd, mul_comm]
  rw [e1]
  first
    | (rw [div_eq_div_iff h4 h2]; ring1)
    | ring1
    | (field_simp; ring1)
    | (field_simp; done)
    | (field_simp; ring)

/-- **The cell errors over the dyadic shells.** For a finite set `S` of grid indices with
`4h ≤ ‖gridPt − z₀‖ < 2^K · 4h`, `h = 1/d`, the cell errors of G4 sum to at most `50`. -/
theorem sum_gridPt_annulus_cell_error_le (K : ℕ) (S : Finset (ZMod d × ZMod d))
    (hS : ∀ p ∈ S, 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
      ‖gridPt p.1 p.2 - zakZeroPt‖ < 2 ^ K * (4 / (d : ℝ))) :
    ∑ p ∈ S, |(∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹) -
        (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2| ≤ 50 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h4d : (0 : ℝ) ≤ 4 / (d : ℝ) := div_nonneg (by norm_num) hd.le
  have hshell : ∀ (k : ℕ) (T : Finset (ZMod d × ZMod d)),
      (∀ p ∈ T, 2 ^ k * (4 / (d : ℝ)) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
        ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * (2 ^ k * (4 / (d : ℝ)))) →
      ∑ p ∈ T, |(∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹) -
        (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2| ≤ 25 / 2 ^ k := by
    intro k T hT
    exact (sum_gridPt_shell_cell_error_le T (le_two_pow_mul_self k h4d) hT).trans_eq
      (shell_cell_const_eq k)
  exact (sum_le_sum_range_of_dyadic
    (fun p : ZMod d × ZMod d => ‖gridPt p.1 p.2 - zakZeroPt‖)
    (fun p : ZMod d × ZMod d =>
      |(∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹) -
        (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2|)
    (4 / (d : ℝ)) (fun k => 25 / 2 ^ k) hshell K S hS).trans (sum_range_div_two_pow_le K)

/-- **The main term over the dyadic shells.** For the same `S`,
`∑ h² / ‖gridPt − z₀‖² ≤ 25 K`: each of the `K` shells contributes at most `25`. -/
theorem sum_gridPt_annulus_inv_sq_le (K : ℕ) (S : Finset (ZMod d × ZMod d))
    (hS : ∀ p ∈ S, 4 / (d : ℝ) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
      ‖gridPt p.1 p.2 - zakZeroPt‖ < 2 ^ K * (4 / (d : ℝ))) :
    ∑ p ∈ S, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2 ≤ 25 * (K : ℝ) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd
  have e4 : 4 / (d : ℝ) = 4 * (1 / (d : ℝ)) := by ring
  have h4d : (0 : ℝ) ≤ 4 / (d : ℝ) := div_nonneg (by norm_num) hd.le
  have h14 : 1 / (d : ℝ) ≤ 4 / (d : ℝ) := by
    rw [e4]
    linarith
  have hshell : ∀ (k : ℕ) (T : Finset (ZMod d × ZMod d)),
      (∀ p ∈ T, 2 ^ k * (4 / (d : ℝ)) ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧
        ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * (2 ^ k * (4 / (d : ℝ)))) →
      ∑ p ∈ T, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2 ≤ 25 := by
    intro k T hT
    exact sum_gridPt_shell_inv_sq_le T (h14.trans (le_two_pow_mul_self k h4d)) hT
  have hconst : ∑ _k ∈ Finset.range K, (25 : ℝ) = 25 * (K : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  exact (sum_le_sum_range_of_dyadic
    (fun p : ZMod d × ZMod d => ‖gridPt p.1 p.2 - zakZeroPt‖)
    (fun p : ZMod d × ZMod d => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2)
    (4 / (d : ℝ)) (fun _ => 25) hshell K S hS).trans_eq hconst

end BLT

end

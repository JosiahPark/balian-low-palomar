module

public import BLTAudit.Basic
public import BLTAudit.OscillatorGaussian
public import BLTAudit.PeriodizationTail

@[expose] public section

/-!
# L4d2. Lower bounds for the sampled norms

With `h = 1/d`, nodes `x_j = j.val / d` and `S_d f = periodize d f`, this file proves:

* `block_sum_sq_ge`: if `c ≤ |F j|` on the `d` consecutive nodes `j = a d + i` (`i < d`), then `c² ≤ h ∑_j F j²`;
* `oscPhi_le_periodize`: `φ (x_j) ≤ S_d φ (j)` (all terms of the series are positive);
* `periodize_sub_center_le`: for `d ≥ 4` and `0 ≤ x_j < 2`, `|S_d f (j) − f (x_j)| ≤ A e^{1/4 − d²/16} · tailConst` (L3d);
* `sampled_norm_oscPhi_ge`: `(e^{−π})² = e^{−2π} ≤ h ∑_j (S_d φ (j))²` for `d ≥ 1` (nodes in `[0, 1)`);
* `sampled_norm_oscPsi_ge`: `(e^{−4π}/2)² ≤ h ∑_j (S_d (xφ) (j))²` for `d ≥ psiThreshold` (nodes in `[1, 2)`, where
  `xφ (x) ≥ e^{−4π}` and the tail is at most `e^{−4π}/2`).

Here `φ = oscPhi` and `xφ = oscPsi` (D1). The item proposed nodes in `[1/2, 1)` for `xφ`; the block `[1, 2)` has exactly `d`
nodes, which makes the count trivial. What this file does NOT prove: the sampled form (L4d3), anything about eigenvalues; nothing
toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- `d` consecutive nodes where `|F| ≥ c` give `c² ≤ h ∑_j F j²`. -/
theorem block_sum_sq_ge {d : ℕ} [NeZero (d * d)] (hd : 0 < d) (a : ℕ) (ha : a * d + d ≤ d * d)
    (F : ZMod (d * d) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ i, i < d → c ≤ |F ((a * d + i : ℕ) : ZMod (d * d))|) :
    c ^ 2 ≤ 1 / (d : ℝ) * ∑ j : ZMod (d * d), F j ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlt : ∀ i, i < d → a * d + i < d * d := fun i hi =>
    lt_of_lt_of_le (Nat.add_lt_add_left hi _) ha
  have hinj : ∀ x ∈ Finset.range d, ∀ y ∈ Finset.range d,
      ((a * d + x : ℕ) : ZMod (d * d)) = ((a * d + y : ℕ) : ZMod (d * d)) → x = y := by
    intro x hx y hy h
    rw [Finset.mem_range] at hx hy
    have h' := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt (hlt x hx), ZMod.val_cast_of_lt (hlt y hy)] at h'
    exact Nat.add_left_cancel h'
  have h1 : ∑ i ∈ Finset.range d, F ((a * d + i : ℕ) : ZMod (d * d)) ^ 2 ≤
      ∑ j : ZMod (d * d), F j ^ 2 := by
    have hsi := Finset.sum_image (f := fun j => F j ^ 2) hinj
    first
      | rw [← hsi]
      | (beta_reduce at hsi; rw [← hsi])
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)
  have h2 : ∑ i ∈ Finset.range d, c ^ 2 ≤
      ∑ i ∈ Finset.range d, F ((a * d + i : ℕ) : ZMod (d * d)) ^ 2 := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [← sq_abs (F _)]
    exact pow_le_pow_left₀ hc (hF i (Finset.mem_range.mp hi)) 2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd']
  linarith

theorem oscPhi_bound (y : ℝ) : |oscPhi y| ≤ 1 * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2) := by
  unfold oscPhi
  rw [abs_of_pos (Real.exp_pos _), one_mul]
  have h4 : 0 ≤ y ^ 4 := by positivity
  nlinarith [mul_nonneg h4 (Real.exp_pos (-Real.pi * y ^ 2)).le]

theorem oscPsi_bound (y : ℝ) : |oscPsi y| ≤ 1 * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2) := by
  unfold oscPsi oscPhi
  rw [abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
  have hy : |y| ≤ 1 + y ^ 4 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y, sq_nonneg (y ^ 2 - 1), abs_nonneg y]
  exact mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le

/-- `φ (x_j) ≤ S_d φ (j)` at the node `j = n`. -/
theorem oscPhi_le_periodize {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (hn : n < d * d) :
    oscPhi ((n : ℝ) / d) ≤ periodize d oscPhi (n : ZMod (d * d)) := by
  obtain ⟨hs, -, -⟩ := periodize_tail_le hd zero_le_one oscPhi_bound (n : ZMod (d * d))
  unfold periodize
  rw [ZMod.val_cast_of_lt hn] at hs ⊢
  have h := hs.le_tsum 0 (fun k _ => (Real.exp_pos _).le)
  simpa using h

/-- Near the origin only the term `k = 0` of `S_d f` is not in the tail of L3d. -/
theorem periodize_sub_center_le {d : ℕ} {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ y, |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) (hd4 : 4 ≤ d) (n : ℕ)
    (hn : n < d * d) (hx0 : 0 ≤ (n : ℝ) / d) (hx2 : (n : ℝ) / d < 2) :
    |periodize d f (n : ZMod (d * d)) - f ((n : ℝ) / d)| ≤
      A * Real.exp (1 / 4 - (d : ℝ) ^ 2 / 16) * tailConst := by
  obtain ⟨hs, hsT, hT⟩ := periodize_tail_le (by omega : 1 ≤ d) hA hf (n : ZMod (d * d))
  have hd4' : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  unfold periodize
  rw [ZMod.val_cast_of_lt hn] at hs hsT hT ⊢
  rw [hs.tsum_eq_add_tsum_ite 0]
  simp only [Int.cast_zero, zero_mul, add_zero, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  refine le_trans (tsum_of_norm_bounded hsT.hasSum (fun k => ?_)) hT
  try beta_reduce
  rw [Real.norm_eq_abs]
  unfold tailTerm
  by_cases hk : k = 0
  · rw [if_pos hk, abs_zero]
    split_ifs
    · exact abs_nonneg _
    · exact le_refl _
  · have hcond : (d : ℝ) / 2 < |(n : ℝ) / d + (k : ℝ) * d| := by
      rcases lt_or_gt_of_ne hk with h | h
      · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have := mul_le_mul_of_nonneg_right hk' (by linarith : (0 : ℝ) ≤ d)
        rw [lt_abs]
        right
        linarith
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have := mul_le_mul_of_nonneg_right hk' (by linarith : (0 : ℝ) ≤ d)
        rw [lt_abs]
        left
        linarith
    rw [if_neg hk, if_pos hcond]
    try exact le_refl _

/-- `h ∑_j (S_d φ (j))² ≥ (e^{−π})² = e^{−2π}`. -/
theorem sampled_norm_oscPhi_ge {d : ℕ} [NeZero (d * d)] (hd : 1 ≤ d) :
    Real.exp (-π) ^ 2 ≤ 1 / (d : ℝ) * ∑ j : ZMod (d * d), periodize d oscPhi j ^ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdd := Nat.le_mul_self d
  refine block_sum_sq_ge (by omega) 0 (by omega) _ (Real.exp_pos _).le (fun i hi => ?_)
  have hn : 0 * d + i < d * d := by omega
  have hx0 : (0 : ℝ) ≤ ((0 * d + i : ℕ) : ℝ) / d := by positivity
  have hx1 : ((0 * d + i : ℕ) : ℝ) / d ≤ 1 := by
    first | rw [div_le_one hdpos] | rw [div_le_one₀ hdpos]
    exact_mod_cast (by omega : 0 * d + i ≤ d)
  have hx2 : (((0 * d + i : ℕ) : ℝ) / d) ^ 2 ≤ 1 := by nlinarith
  refine le_trans ?_ (le_trans (oscPhi_le_periodize hd _ hn) (le_abs_self _))
  unfold oscPhi
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])

/-- The constant `32 e^{1/4} e^{4π} · tailConst` of the threshold for `xφ`. -/
def psiK : ℝ := 32 * (Real.exp (1 / 4) * Real.exp (4 * π)) * tailConst

/-- From `d ≥ psiThreshold` on, the L3d tail is at most `e^{−4π}/2`. -/
def psiThreshold : ℕ := ⌈psiK⌉₊ + 4

theorem tail_small {d : ℕ} (hd : psiThreshold ≤ d) :
    1 * Real.exp (1 / 4 - (d : ℝ) ^ 2 / 16) * tailConst ≤ Real.exp (-(4 * π)) / 2 := by
  unfold psiThreshold at hd
  have hK := Nat.le_ceil psiK
  have hd' : (⌈psiK⌉₊ : ℝ) + 4 ≤ d := by exact_mod_cast hd
  have hKdef : psiK = 32 * (Real.exp (1 / 4) * Real.exp (4 * π)) * tailConst := rfl
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hS1 : (d : ℝ) ^ 2 / 16 + 1 ≤ Real.exp ((d : ℝ) ^ 2 / 16) := Real.add_one_le_exp _
  have htc : 0 < tailConst := tailConst_pos
  have hBpos : 0 < Real.exp (4 * π) := Real.exp_pos _
  have hBne : Real.exp (4 * π) ≠ 0 := hBpos.ne'
  have key : 2 * (Real.exp (1 / 4) * Real.exp (4 * π)) * tailConst ≤ Real.exp ((d : ℝ) ^ 2 / 16) := by
    linarith
  rw [Real.exp_sub, Real.exp_neg, one_mul, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
  have h1 : Real.exp (1 / 4) * tailConst =
      (Real.exp (4 * π))⁻¹ / 2 * (2 * (Real.exp (1 / 4) * Real.exp (4 * π)) * tailConst) := by
    first
      | (field_simp; ring)
      | field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- At the nodes `x_j ∈ [1, 2)`, `|S_d (xφ) (j)| ≥ e^{−4π}/2` once the tail is small. -/
theorem oscPsi_node_ge {d : ℕ} (hd4 : 4 ≤ d)
    (hT : 1 * Real.exp (1 / 4 - (d : ℝ) ^ 2 / 16) * tailConst ≤ Real.exp (-(4 * π)) / 2)
    (i : ℕ) (hi : i < d) :
    Real.exp (-(4 * π)) / 2 ≤ |periodize d oscPsi ((1 * d + i : ℕ) : ZMod (d * d))| := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmul := Nat.mul_le_mul (show 2 ≤ d by omega) (le_refl d)
  have hn : 1 * d + i < d * d := by omega
  have hir : (i : ℝ) < d := by exact_mod_cast hi
  have hx1 : (1 : ℝ) ≤ ((1 * d + i : ℕ) : ℝ) / d := by
    rw [le_div_iff₀ hdpos]
    push_cast
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hx2 : ((1 * d + i : ℕ) : ℝ) / d < 2 := by
    rw [div_lt_iff₀ hdpos]
    push_cast
    linarith
  have hc := periodize_sub_center_le zero_le_one oscPsi_bound hd4 _ hn (by linarith) hx2
  have hpsi : Real.exp (-(4 * π)) ≤ oscPsi (((1 * d + i : ℕ) : ℝ) / d) := by
    unfold oscPsi oscPhi
    have hsq : (((1 * d + i : ℕ) : ℝ) / d) ^ 2 < 4 := by nlinarith
    have he : Real.exp (-(4 * π)) ≤ Real.exp (-Real.pi * (((1 * d + i : ℕ) : ℝ) / d) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    nlinarith [Real.exp_pos (-(4 * π)), Real.exp_pos (-Real.pi * (((1 * d + i : ℕ) : ℝ) / d) ^ 2)]
  rw [abs_le] at hc
  rw [le_abs]
  left
  linarith [hc.1]

/-- `h ∑_j (S_d (xφ) (j))² ≥ (e^{−4π}/2)²` for `d ≥ psiThreshold`. -/
theorem sampled_norm_oscPsi_ge {d : ℕ} [NeZero (d * d)] (hd : psiThreshold ≤ d) :
    (Real.exp (-(4 * π)) / 2) ^ 2 ≤ 1 / (d : ℝ) * ∑ j : ZMod (d * d), periodize d oscPsi j ^ 2 := by
  have hd4 : 4 ≤ d := by
    unfold psiThreshold at hd
    omega
  have hmul := Nat.mul_le_mul (show 2 ≤ d by omega) (le_refl d)
  exact block_sum_sq_ge (by omega) 1 (by omega) _ (by positivity)
    (fun i hi => oscPsi_node_ge hd4 (tail_small hd) i hi)

end BLT

end

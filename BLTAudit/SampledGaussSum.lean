module

public import BLTAudit.Basic
public import BLTAudit.PeriodizationTail
public import BLTAudit.ZakEnergyIdentity
public import BLTAudit.LowerBoundBookkeeping

@[expose] public section

/-!
# L3e5. Sampled sums of Gaussian-dominated periodizations

For `g : ℝ → ℝ` with `|g y| ≤ B e^{−y²}` for all `y`, `1 ≤ d` and `x_j = j.val / d` (`j : ZMod (d * d)`), this file proves
(`sampled_gauss_sum`)

  `(1/d) ∑_j (∑' k : ℤ, |g (x_j + k d)|)² ≤ sampledConst · B²`,

with the absolute constant `sampledConst = 2 (e^{1/4} tailConst)² e^{1/4} (e + 1)` (`tailConst = ∑_k e^{−|k|/4}` of L3d).
The summability hypothesis of the roadmap item is not needed: the series `∑_k |g (x + k d)|` converges by
comparison (`abs_shift_tsum_le`).

Route: for `0 ≤ x ≤ d`, `e^{−(x + k d)²} ≤ e^{1/4} W(x) e^{−|k|/4}` with `W(x) = e^{−x²} + e^{−(d − x)²}`
(`exp_shift_le`; `k ≥ 0` and `k < 0` separately, using `int_le_sq` of I5), so `∑_k |g (x + k d)| ≤ B e^{1/4} W(x) tailConst`.
As `W ≤ 2`, the square is at most `2 (B e^{1/4} tailConst)² W(x)`. Then `e^{−t²} ≤ e^{1/4} e^{−t}` and two telescoping
sums give `(1/d) ∑_j W(x_j) ≤ e^{1/4} (e + 1)` (`sampleWeight_sum_le`).

What this file does NOT prove: the residual bound (L3e6) or anything about `Q_d`; nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real Finset

/-- `W(x) = e^{−x²} + e^{−(D − x)²}`. -/
def sampleWeight (D x : ℝ) : ℝ := Real.exp (-x ^ 2) + Real.exp (-(D - x) ^ 2)

/-- The absolute constant of `sampled_gauss_sum`. -/
def sampledConst : ℝ :=
  2 * (Real.exp (1 / 4) * tailConst) ^ 2 * (Real.exp (1 / 4) * (Real.exp 1 + 1))

theorem exp_neg_sq_le_exp_neg (t : ℝ) : Real.exp (-t ^ 2) ≤ Real.exp (1 / 4) * Real.exp (-t) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (t - 1 / 2)]

theorem exp_shift_le {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x ≤ d) (k : ℤ) :
    Real.exp (-(x + k * d) ^ 2) ≤ Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4) := by
  have hd2 : (1 : ℝ) ≤ d ^ 2 := by nlinarith
  by_cases hk : 0 ≤ k
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have habs : |(k : ℝ)| = k := abs_of_nonneg hk'
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast int_le_sq k
    have h1 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * d ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hd2
    have h2 : 0 ≤ x * k * d := mul_nonneg (mul_nonneg hx0 hk') (by linarith)
    have key : -(x + k * d) ^ 2 ≤ -x ^ 2 + -|(k : ℝ)| / 4 := by
      rw [habs]
      nlinarith
    have hW : Real.exp (-x ^ 2) ≤ Real.exp (1 / 4) * sampleWeight d x := by
      unfold sampleWeight
      have e1 : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
      have e2 := Real.exp_pos (-x ^ 2)
      have e3 := Real.exp_pos (-(d - x) ^ 2)
      nlinarith [mul_le_mul_of_nonneg_right e1 (add_pos e2 e3).le]
    calc Real.exp (-(x + k * d) ^ 2) ≤ Real.exp (-x ^ 2 + -|(k : ℝ)| / 4) := Real.exp_le_exp.mpr key
      _ = Real.exp (-x ^ 2) * Real.exp (-|(k : ℝ)| / 4) := Real.exp_add _ _
      _ ≤ Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4) :=
          mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le
  · have hk1 : k ≤ -1 := by omega
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    have habs : |(k : ℝ)| = -k := abs_of_neg (by linarith)
    have hsq : (-(k : ℝ) - 1) ≤ (-(k : ℝ) - 1) ^ 2 := by
      have h := int_le_sq (-k - 1)
      exact_mod_cast h
    have a1 : 0 ≤ (d - x) * ((-(k : ℝ) - 1) * d) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have a2 : (-(k : ℝ) - 1) ^ 2 ≤ (-(k : ℝ) - 1) ^ 2 * d ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hd2
    have ex : (x + k * d) ^ 2 = (d - x) ^ 2 + 2 * ((d - x) * ((-(k : ℝ) - 1) * d))
        + (-(k : ℝ) - 1) ^ 2 * d ^ 2 := by ring
    have key : -(x + k * d) ^ 2 ≤ 1 / 4 + (-(d - x) ^ 2 + -|(k : ℝ)| / 4) := by
      rw [habs, ex]
      nlinarith
    have hW : Real.exp (-(d - x) ^ 2) ≤ sampleWeight d x := by
      unfold sampleWeight
      linarith [Real.exp_pos (-x ^ 2)]
    calc Real.exp (-(x + k * d) ^ 2) ≤ Real.exp (1 / 4 + (-(d - x) ^ 2 + -|(k : ℝ)| / 4)) :=
          Real.exp_le_exp.mpr key
      _ = Real.exp (1 / 4) * (Real.exp (-(d - x) ^ 2) * Real.exp (-|(k : ℝ)| / 4)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (1 / 4) * (sampleWeight d x * Real.exp (-|(k : ℝ)| / 4)) := by gcongr
      _ = Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4) := by ring

/-- `∑_k |g (x + k d)| ≤ B e^{1/4} W(x) tailConst` for `0 ≤ x ≤ d`, with summability. -/
theorem abs_shift_tsum_le {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x ≤ d) {g : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ y, |g y| ≤ B * Real.exp (-y ^ 2)) :
    Summable (fun k : ℤ => |g (x + k * d)|) ∧
      ∑' k : ℤ, |g (x + k * d)| ≤ B * Real.exp (1 / 4) * sampleWeight d x * tailConst := by
  have hle : ∀ k : ℤ, |g (x + k * d)| ≤
      B * Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4) := by
    intro k
    calc |g (x + k * d)| ≤ B * Real.exp (-(x + k * d) ^ 2) := hg _
      _ ≤ B * (Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4)) :=
          mul_le_mul_of_nonneg_left (exp_shift_le hd hx0 hxd k) hB
      _ = B * Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4) := by ring
  have hmaj : Summable (fun k : ℤ =>
      B * Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4)) :=
    summable_exp_abs_int.mul_left _
  have hs : Summable (fun k : ℤ => |g (x + k * d)|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hle hmaj
  refine ⟨hs, ?_⟩
  calc ∑' k : ℤ, |g (x + k * d)|
      ≤ ∑' k : ℤ, B * Real.exp (1 / 4) * sampleWeight d x * Real.exp (-|(k : ℝ)| / 4) :=
        Summable.tsum_le_tsum hle hs hmaj
    _ = B * Real.exp (1 / 4) * sampleWeight d x * tailConst := by
        rw [tsum_mul_left]
        rfl

theorem tele_term_up {d : ℝ} (hd : 1 ≤ d) (t : ℝ) :
    1 / d * Real.exp (-t) ≤ Real.exp 1 * (Real.exp (-t) - Real.exp (-(t + 1 / d))) := by
  have hd0 : 0 < d := by linarith
  have h1 : 1 / d ≤ Real.exp (1 / d) - 1 := by linarith [Real.add_one_le_exp (1 / d)]
  have hle1 : 1 / d ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hd
      | exact (div_le_one hd0).mpr hd
      | (rw [div_le_iff₀ hd0]; linarith)
  have e : Real.exp (-t) = Real.exp (-(t + 1 / d)) * Real.exp (1 / d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-t) ≤ Real.exp 1 * Real.exp (-(t + 1 / d)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hp := Real.exp_pos (-(t + 1 / d))
  calc 1 / d * Real.exp (-t) ≤ 1 / d * (Real.exp 1 * Real.exp (-(t + 1 / d))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.exp 1 * (Real.exp (-(t + 1 / d)) * (1 / d)) := by ring
    _ ≤ Real.exp 1 * (Real.exp (-(t + 1 / d)) * (Real.exp (1 / d) - 1)) := by gcongr
    _ = Real.exp 1 * (Real.exp (-t) - Real.exp (-(t + 1 / d))) := by rw [e]; ring

theorem tele_term_down {d : ℝ} (hd : 1 ≤ d) (s : ℝ) :
    1 / d * Real.exp (-s) ≤ Real.exp (-(s - 1 / d)) - Real.exp (-s) := by
  have h1 : 1 / d ≤ Real.exp (1 / d) - 1 := by linarith [Real.add_one_le_exp (1 / d)]
  have e : Real.exp (-(s - 1 / d)) = Real.exp (-s) * Real.exp (1 / d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := Real.exp_pos (-s)
  rw [e]
  calc 1 / d * Real.exp (-s) = Real.exp (-s) * (1 / d) := by ring
    _ ≤ Real.exp (-s) * (Real.exp (1 / d) - 1) := mul_le_mul_of_nonneg_left h1 hp.le
    _ = Real.exp (-s) * Real.exp (1 / d) - Real.exp (-s) := by ring

theorem tele_sum_up {d : ℝ} (hd : 1 ≤ d) (N : ℕ) :
    1 / d * ∑ i ∈ range N, Real.exp (-((i : ℝ) / d)) ≤ Real.exp 1 := by
  rw [mul_sum]
  calc ∑ i ∈ range N, 1 / d * Real.exp (-((i : ℝ) / d))
      ≤ ∑ i ∈ range N, Real.exp 1 * (Real.exp (-((i : ℝ) / d)) - Real.exp (-(((i + 1 : ℕ) : ℝ) / d))) := by
        apply sum_le_sum
        intro i _
        have h := tele_term_up hd ((i : ℝ) / d)
        have e : (i : ℝ) / d + 1 / d = ((i + 1 : ℕ) : ℝ) / d := by push_cast; ring
        rw [e] at h
        exact h
    _ = Real.exp 1 * (Real.exp (-(((0 : ℕ) : ℝ) / d)) - Real.exp (-((N : ℝ) / d))) := by
        rw [← mul_sum, sum_range_sub' (fun i : ℕ => Real.exp (-((i : ℝ) / d)))]
    _ ≤ Real.exp 1 := by
        have h := Real.exp_pos (-((N : ℝ) / d))
        simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero]
        nlinarith [mul_pos (Real.exp_pos 1) h]

theorem tele_sum_down {D d : ℝ} (hd : 1 ≤ d) (N : ℕ) :
    1 / d * ∑ i ∈ range N, Real.exp (-(D - (i : ℝ) / d)) ≤ Real.exp (-(D - (N : ℝ) / d)) := by
  rw [mul_sum]
  calc ∑ i ∈ range N, 1 / d * Real.exp (-(D - (i : ℝ) / d))
      ≤ ∑ i ∈ range N, (Real.exp (-(D - ((i + 1 : ℕ) : ℝ) / d)) - Real.exp (-(D - (i : ℝ) / d))) := by
        apply sum_le_sum
        intro i _
        have h := tele_term_down hd (D - (i : ℝ) / d)
        have e : D - (i : ℝ) / d - 1 / d = D - ((i + 1 : ℕ) : ℝ) / d := by push_cast; ring
        rw [e] at h
        exact h
    _ = Real.exp (-(D - (N : ℝ) / d)) - Real.exp (-(D - ((0 : ℕ) : ℝ) / d)) :=
        sum_range_sub (fun i : ℕ => Real.exp (-(D - (i : ℝ) / d))) N
    _ ≤ Real.exp (-(D - (N : ℝ) / d)) := by
        linarith [Real.exp_pos (-(D - ((0 : ℕ) : ℝ) / d))]

/-- `(1/d) ∑_j W(x_j) ≤ e^{1/4} (e + 1)`. -/
theorem sampleWeight_sum_le {d : ℕ} [NeZero (d * d)] (hd : 1 ≤ d) :
    1 / (d : ℝ) * ∑ j : ZMod (d * d), sampleWeight d ((j.val : ℝ) / d)
      ≤ Real.exp (1 / 4) * (Real.exp 1 + 1) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  rw [sum_zmod_eq_sum_range (fun j : ZMod (d * d) => sampleWeight d ((j.val : ℝ) / d))]
  have hval : ∀ i ∈ range (d * d), sampleWeight d ((((i : ℕ) : ZMod (d * d)).val : ℝ) / d)
      = sampleWeight d ((i : ℝ) / d) := by
    intro i hi
    rw [zmod_val_natCast_of_lt (mem_range.mp hi)]
  rw [sum_congr rfl hval]
  have hterm : ∀ i ∈ range (d * d), sampleWeight d ((i : ℝ) / d) ≤
      Real.exp (1 / 4) * Real.exp (-((i : ℝ) / d)) + Real.exp (1 / 4) * Real.exp (-((d : ℝ) - (i : ℝ) / d)) := by
    intro i _
    unfold sampleWeight
    exact add_le_add (exp_neg_sq_le_exp_neg _) (exp_neg_sq_le_exp_neg _)
  have hA := tele_sum_up hdR (d * d)
  have hB := tele_sum_down (D := (d : ℝ)) hdR (d * d)
  have hN : Real.exp (-((d : ℝ) - ((d * d : ℕ) : ℝ) / d)) = 1 := by
    rw [Nat.cast_mul, mul_div_assoc, div_self hd0.ne', mul_one, sub_self, neg_zero, Real.exp_zero]
  rw [hN] at hB
  calc 1 / (d : ℝ) * ∑ i ∈ range (d * d), sampleWeight d ((i : ℝ) / d)
      ≤ 1 / (d : ℝ) * ∑ i ∈ range (d * d), (Real.exp (1 / 4) * Real.exp (-((i : ℝ) / d))
          + Real.exp (1 / 4) * Real.exp (-((d : ℝ) - (i : ℝ) / d))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    _ = Real.exp (1 / 4) * (1 / (d : ℝ) * ∑ i ∈ range (d * d), Real.exp (-((i : ℝ) / d))
          + 1 / (d : ℝ) * ∑ i ∈ range (d * d), Real.exp (-((d : ℝ) - (i : ℝ) / d))) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        ring
    _ ≤ Real.exp (1 / 4) * (Real.exp 1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (Real.exp_pos _).le

/-- **L3e5.** The sampled sum of squares of a Gaussian-dominated periodization is at most `sampledConst · B²`. -/
theorem sampled_gauss_sum {d : ℕ} [NeZero (d * d)] (hd : 1 ≤ d) {g : ℝ → ℝ} {B : ℝ}
    (hg : ∀ y, |g y| ≤ B * Real.exp (-y ^ 2)) :
    1 / (d : ℝ) * ∑ j : ZMod (d * d), (∑' k : ℤ, |g ((j.val : ℝ) / d + k * d)|) ^ 2
      ≤ sampledConst * B ^ 2 := by
  have hB : 0 ≤ B := by
    have h0 := hg 0
    have e : Real.exp (-(0 : ℝ) ^ 2) = 1 := by simp
    rw [e, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpt : ∀ j : ZMod (d * d), (∑' k : ℤ, |g ((j.val : ℝ) / d + k * d)|) ^ 2 ≤
      (B * Real.exp (1 / 4) * tailConst) ^ 2 * (2 * sampleWeight d ((j.val : ℝ) / d)) := by
    intro j
    have hx0 : 0 ≤ (j.val : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hd0.le
    have hlt : (j.val : ℝ) < (d : ℝ) * d := by exact_mod_cast ZMod.val_lt j
    have hxd : (j.val : ℝ) / d ≤ d := by
      rw [div_le_iff₀ hd0]
      linarith
    obtain ⟨_, hle⟩ := abs_shift_tsum_le hdR hx0 hxd hB hg
    have hG0 : 0 ≤ ∑' k : ℤ, |g ((j.val : ℝ) / d + k * d)| := tsum_nonneg (fun k => abs_nonneg _)
    have hW0 : 0 ≤ sampleWeight d ((j.val : ℝ) / d) := by
      unfold sampleWeight
      positivity
    have hW2 : sampleWeight d ((j.val : ℝ) / d) ≤ 2 := by
      unfold sampleWeight
      have e1 : Real.exp (-((j.val : ℝ) / d) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have e2 : Real.exp (-((d : ℝ) - (j.val : ℝ) / d) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    calc (∑' k : ℤ, |g ((j.val : ℝ) / d + k * d)|) ^ 2
        ≤ (B * Real.exp (1 / 4) * sampleWeight d ((j.val : ℝ) / d) * tailConst) ^ 2 := by
          first
            | exact pow_le_pow_left₀ hG0 hle 2
            | nlinarith
      _ = (B * Real.exp (1 / 4) * tailConst) ^ 2
            * (sampleWeight d ((j.val : ℝ) / d) * sampleWeight d ((j.val : ℝ) / d)) := by ring
      _ ≤ (B * Real.exp (1 / 4) * tailConst) ^ 2 * (2 * sampleWeight d ((j.val : ℝ) / d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 hW0) (sq_nonneg _)
  have hS := sampleWeight_sum_le (d := d) hd
  calc 1 / (d : ℝ) * ∑ j : ZMod (d * d), (∑' k : ℤ, |g ((j.val : ℝ) / d + k * d)|) ^ 2
      ≤ 1 / (d : ℝ) * ∑ j : ZMod (d * d),
          (B * Real.exp (1 / 4) * tailConst) ^ 2 * (2 * sampleWeight d ((j.val : ℝ) / d)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hpt j)) (by positivity)
    _ = 2 * (B * Real.exp (1 / 4) * tailConst) ^ 2 *
          (1 / (d : ℝ) * ∑ j : ZMod (d * d), sampleWeight d ((j.val : ℝ) / d)) := by
        rw [← mul_sum, ← mul_sum]
        ring
    _ ≤ 2 * (B * Real.exp (1 / 4) * tailConst) ^ 2 * (Real.exp (1 / 4) * (Real.exp 1 + 1)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = sampledConst * B ^ 2 := by
        unfold sampledConst
        ring

end BLT

end

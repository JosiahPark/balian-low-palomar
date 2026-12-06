module

public import BLTAudit.Basic

@[expose] public section

/-!
# L3d. Tails of the periodization

`periodize d f j = ∑' k : ℤ, f (j.val / d + k d)` for `j : ZMod (d * d)` is the periodization
`S_d f (j) = ∑_k f (x_j + k d)`, `x_j = j.val / d`, of Appendix A.1 of the note.

Proved here, for `f : ℝ → ℝ` with `|f y| ≤ A (1 + y⁴) e^{−πy²}` (`A ≥ 0`) and `d ≥ 1`:
* `abs_le_exp_neg_sq`: `|f y| ≤ A e^{−y²}` (from `1 + y⁴ ≤ e^{2y²}` and `π > 3`);
* `summable_shift_terms`: for `0 ≤ x < d` the series `∑_k f (x + k d)` is summable, so the series of
  `periodize` converges (`periodize_tail_le`, first part);
* `tail_sum_le`: the terms with `|x + k d| > d/2` (collected in `tailTerm`, in absolute value) form a
  summable family with `∑_k tailTerm d f x k ≤ A e^{1/4} e^{−d²/16} · tailConst`, where
  `tailConst = ∑_{k ∈ ℤ} e^{−|k|/4}` is an absolute constant (`tailConst_pos`). So the item holds with
  the explicit constants `c = 1/16` and `C = e^{1/4} tailConst`.
* `periodize_tail_le`: the same at the nodes `x_j = j.val / d`, `j : ZMod (d * d)`.

The key estimate is `sq_ge_of_far`: for `0 ≤ x < d`, `|x + k d| ≥ (|k| − 1) d` and `|x + k d| > d/2`
give `(x + k d)² ≥ d²/16 + |k|/4 − 1/4`.

What this file does NOT prove: the residual bound (A5)–(A6) (L3e), or any statement about the
derivatives of the periodization; nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- The periodization `S_d f (j) = ∑_{k ∈ ℤ} f (x_j + k d)`, `x_j = j.val / d`, on `ZMod (d * d)`. -/
def periodize (d : ℕ) (f : ℝ → ℝ) (j : ZMod (d * d)) : ℝ :=
  ∑' k : ℤ, f ((j.val : ℝ) / d + (k : ℝ) * d)

/-- The terms of the periodization at `x` with `|x + k d| > d/2`, in absolute value (zero otherwise). -/
def tailTerm (d : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℤ) : ℝ :=
  if d / 2 < |x + (k : ℝ) * d| then |f (x + (k : ℝ) * d)| else 0

/-- The absolute constant `∑_{k ∈ ℤ} e^{−|k|/4}`. -/
def tailConst : ℝ := ∑' k : ℤ, Real.exp (-|(k : ℝ)| / 4)

lemma exp_abs_natCast_div (n : ℕ) :
    Real.exp (-|((n : ℤ) : ℝ)| / 4) = Real.exp (-1 / 4) ^ n := by
  have h : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  first | (rw [h]; ring) | ring | (simp only [h]; ring)

lemma exp_abs_neg_natCast_div (n : ℕ) :
    Real.exp (-|((-(n : ℤ) : ℤ) : ℝ)| / 4) = Real.exp (-1 / 4) ^ n := by
  have h : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  first | (rw [abs_neg, h]; ring) | (rw [h]; ring) | ring | (simp only [abs_neg, h]; ring)

theorem summable_exp_abs_int : Summable (fun k : ℤ => Real.exp (-|(k : ℝ)| / 4)) := by
  have h0 : 0 ≤ Real.exp (-1 / 4) := (Real.exp_pos _).le
  have h1 : Real.exp (-1 / 4) < 1 := by
    have h := Real.exp_lt_exp.mpr (show (-1 / 4 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h
  have hg := summable_geometric_of_lt_one h0 h1
  have hp : Summable (fun n : ℕ => Real.exp (-|((n : ℤ) : ℝ)| / 4)) :=
    hg.congr fun n => (exp_abs_natCast_div n).symm
  have hn : Summable (fun n : ℕ => Real.exp (-|((-(n : ℤ) : ℤ) : ℝ)| / 4)) :=
    hg.congr fun n => (exp_abs_neg_natCast_div n).symm
  first
    | exact Summable.of_nat_of_neg hp hn
    | exact summable_int_iff_summable_nat_and_neg.mpr ⟨hp, hn⟩

theorem tailConst_pos : 0 < tailConst := by
  unfold tailConst
  first
    | exact tsum_pos summable_exp_abs_int (fun k => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    | exact summable_exp_abs_int.tsum_pos (fun k => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    | exact lt_of_lt_of_le (Real.exp_pos _)
        (summable_exp_abs_int.le_tsum 0 (fun k _ => (Real.exp_pos _).le))

lemma one_add_pow_four_le_exp (y : ℝ) : 1 + y ^ 4 ≤ Real.exp (2 * y ^ 2) := by
  have h := Real.add_one_le_exp (y ^ 2)
  have h0 : 0 ≤ y ^ 2 + 1 := by positivity
  calc 1 + y ^ 4 ≤ (y ^ 2 + 1) * (y ^ 2 + 1) := by nlinarith [sq_nonneg y]
    _ ≤ Real.exp (y ^ 2) * Real.exp (y ^ 2) := mul_le_mul h h h0 (Real.exp_pos _).le
    _ = Real.exp (2 * y ^ 2) := by rw [← Real.exp_add]; congr 1; ring

lemma weight_le_exp (y : ℝ) :
    (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2) ≤ Real.exp (-y ^ 2) := by
  calc (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)
      ≤ Real.exp (2 * y ^ 2) * Real.exp (-Real.pi * y ^ 2) :=
        mul_le_mul_of_nonneg_right (one_add_pow_four_le_exp y) (Real.exp_pos _).le
    _ = Real.exp (2 * y ^ 2 + -Real.pi * y ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-y ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg y)]

lemma abs_le_exp_neg_sq {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ y, |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) (y : ℝ) :
    |f y| ≤ A * Real.exp (-y ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (weight_le_exp y) hA
  calc |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2) := hf y
    _ = A * ((1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) := by ring
    _ ≤ A * Real.exp (-y ^ 2) := h

lemma sub_one_mul_le_abs {d x : ℝ} (hx0 : 0 ≤ x) (hxd : x < d) (k : ℤ) :
    (|(k : ℝ)| - 1) * d ≤ |x + (k : ℝ) * d| := by
  by_cases hk : 0 ≤ k
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg hk']
    calc ((k : ℝ) - 1) * d ≤ (k : ℝ) * d := by nlinarith
      _ ≤ x + (k : ℝ) * d := by linarith
      _ ≤ |x + (k : ℝ) * d| := le_abs_self _
  · have hk0 : k < 0 := not_le.mp hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast hk0
    rw [abs_of_neg hk']
    calc (-(k : ℝ) - 1) * d = -(d + (k : ℝ) * d) := by ring
      _ ≤ -(x + (k : ℝ) * d) := by linarith
      _ ≤ |x + (k : ℝ) * d| := neg_le_abs _

lemma sq_ge_all {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x < d) (k : ℤ) :
    |(k : ℝ)| / 4 - d - 1 / 4 ≤ (x + (k : ℝ) * d) ^ 2 := by
  have hk := sub_one_mul_le_abs hx0 hxd k
  have ha : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have h1 : |(k : ℝ)| - d ≤ |x + (k : ℝ) * d| := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hd)]
  rw [← sq_abs (x + (k : ℝ) * d)]
  nlinarith [sq_nonneg (|x + (k : ℝ) * d| - 1 / 2)]

lemma sq_ge_of_far {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x < d) (k : ℤ)
    (h : d / 2 < |x + (k : ℝ) * d|) :
    d ^ 2 / 16 + |(k : ℝ)| / 4 - 1 / 4 ≤ (x + (k : ℝ) * d) ^ 2 := by
  have hk := sub_one_mul_le_abs hx0 hxd k
  have ha : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hu : 0 ≤ |x + (k : ℝ) * d| := abs_nonneg _
  have h1 : |(k : ℝ)| - d ≤ |x + (k : ℝ) * d| := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hd)]
  have hp : (0 : ℝ) ≤ |x + (k : ℝ) * d| - d / 2 := by linarith
  have hq : (0 : ℝ) ≤ |x + (k : ℝ) * d| + d / 2 := by linarith
  rw [← sq_abs (x + (k : ℝ) * d)]
  nlinarith [mul_nonneg hp hq, mul_nonneg hp hu, mul_nonneg (sub_nonneg.mpr hd) hu,
    sq_nonneg (d / 4 - 1 / 2)]

theorem abs_term_le {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x < d) {f : ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ y, |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) (k : ℤ) :
    |f (x + (k : ℝ) * d)| ≤ A * Real.exp (d + 1 / 4) * Real.exp (-|(k : ℝ)| / 4) := by
  have h1 := abs_le_exp_neg_sq hA hf (x + (k : ℝ) * d)
  have h2 := sq_ge_all hd hx0 hxd k
  have h3 : Real.exp (-(x + (k : ℝ) * d) ^ 2) ≤
      Real.exp (d + 1 / 4) * Real.exp (-|(k : ℝ)| / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc |f (x + (k : ℝ) * d)| ≤ A * Real.exp (-(x + (k : ℝ) * d) ^ 2) := h1
    _ ≤ A * (Real.exp (d + 1 / 4) * Real.exp (-|(k : ℝ)| / 4)) :=
        mul_le_mul_of_nonneg_left h3 hA
    _ = A * Real.exp (d + 1 / 4) * Real.exp (-|(k : ℝ)| / 4) := by ring

/-- The series `∑_k f (x + k d)` converges for `0 ≤ x < d`. -/
theorem summable_shift_terms {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x < d) {f : ℝ → ℝ}
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ y, |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) :
    Summable (fun k : ℤ => f (x + (k : ℝ) * d)) := by
  have hm : Summable (fun k : ℤ => A * Real.exp (d + 1 / 4) * Real.exp (-|(k : ℝ)| / 4)) :=
    summable_exp_abs_int.mul_left _
  have habs : Summable (fun k : ℤ => |f (x + (k : ℝ) * d)|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) (abs_term_le hd hx0 hxd hA hf) hm
  first
    | exact summable_abs_iff.mp habs
    | exact habs.of_abs
    | exact Summable.of_norm habs

lemma tailTerm_nonneg (d : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℤ) : 0 ≤ tailTerm d f x k := by
  unfold tailTerm
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem tailTerm_le {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x < d) {f : ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ y, |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) (k : ℤ) :
    tailTerm d f x k ≤ A * Real.exp (1 / 4 - d ^ 2 / 16) * Real.exp (-|(k : ℝ)| / 4) := by
  unfold tailTerm
  split_ifs with h
  · have h1 := abs_le_exp_neg_sq hA hf (x + (k : ℝ) * d)
    have h2 := sq_ge_of_far hd hx0 hxd k h
    have h3 : Real.exp (-(x + (k : ℝ) * d) ^ 2) ≤
        Real.exp (1 / 4 - d ^ 2 / 16) * Real.exp (-|(k : ℝ)| / 4) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    calc |f (x + (k : ℝ) * d)| ≤ A * Real.exp (-(x + (k : ℝ) * d) ^ 2) := h1
      _ ≤ A * (Real.exp (1 / 4 - d ^ 2 / 16) * Real.exp (-|(k : ℝ)| / 4)) :=
          mul_le_mul_of_nonneg_left h3 hA
      _ = A * Real.exp (1 / 4 - d ^ 2 / 16) * Real.exp (-|(k : ℝ)| / 4) := by ring
  · exact mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le

/-- The tail of the periodization: the terms with `|x + k d| > d/2` add up to at most
`A e^{1/4} e^{−d²/16} · tailConst`. -/
theorem tail_sum_le {d x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hxd : x < d) {f : ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ y, |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) :
    Summable (tailTerm d f x) ∧
      ∑' k : ℤ, tailTerm d f x k ≤ A * Real.exp (1 / 4 - d ^ 2 / 16) * tailConst := by
  have hm : Summable
      (fun k : ℤ => A * Real.exp (1 / 4 - d ^ 2 / 16) * Real.exp (-|(k : ℝ)| / 4)) :=
    summable_exp_abs_int.mul_left _
  have hs : Summable (tailTerm d f x) :=
    Summable.of_nonneg_of_le (tailTerm_nonneg d f x) (tailTerm_le hd hx0 hxd hA hf) hm
  refine ⟨hs, ?_⟩
  calc ∑' k : ℤ, tailTerm d f x k
      ≤ ∑' k : ℤ, A * Real.exp (1 / 4 - d ^ 2 / 16) * Real.exp (-|(k : ℝ)| / 4) :=
        hasSum_le (tailTerm_le hd hx0 hxd hA hf) hs.hasSum hm.hasSum
    _ = A * Real.exp (1 / 4 - d ^ 2 / 16) * tailConst := by
        first
          | (unfold tailConst; exact tsum_mul_left)
          | (unfold tailConst; exact summable_exp_abs_int.tsum_mul_left _)

/-- L3d at the nodes `x_j = j.val / d`: the series of `periodize d f j` converges, and its terms with
`|x_j + k d| > d/2` add up to at most `A e^{1/4} e^{−d²/16} · tailConst`. -/
theorem periodize_tail_le {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ y, |f y| ≤ A * (1 + y ^ 4) * Real.exp (-Real.pi * y ^ 2)) (j : ZMod (d * d)) :
    Summable (fun k : ℤ => f ((j.val : ℝ) / d + (k : ℝ) * d)) ∧
      Summable (tailTerm d f ((j.val : ℝ) / d)) ∧
      ∑' k : ℤ, tailTerm d f ((j.val : ℝ) / d) k ≤
        A * Real.exp (1 / 4 - (d : ℝ) ^ 2 / 16) * tailConst := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  haveI : NeZero (d * d) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  have hlt : j.val < d * d := ZMod.val_lt j
  have hx0 : (0 : ℝ) ≤ (j.val : ℝ) / d := by positivity
  have hxd : (j.val : ℝ) / d < d := by
    first | rw [div_lt_iff₀ hdpos] | rw [div_lt_iff hdpos]
    exact_mod_cast hlt
  exact ⟨summable_shift_terms hd' hx0 hxd hA hf, tail_sum_le hd' hx0 hxd hA hf⟩

end BLT

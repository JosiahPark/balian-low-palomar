module

public import BLTAudit.CentredDifference

@[expose] public section

/-!
# L3c. The expansion of the potential to fourth order

Proved here:

* `abs_sin_le_self_of_nonneg`: `|sin t| ≤ t` for `t ≥ 0`;
* `sin_sq_taylor_nonneg`, `sin_sq_taylor`: `|sin z ^ 2 − (z² − z⁴/3)| ≤ 2 z⁶ / 45` for every real `z`
  (the case `z ≥ 0` by applying `abs_le_of_hasDerivAt_pow_bound` of L3b five times along the chain
  `g = sin² t − t² + t⁴/3`, `g′`, `g″`, `g‴`, `g⁗ = 16 sin² t ≤ 16 t²`; the case `z < 0` by evenness);
* `potential_taylor`: for `h > 0` and `V x = 4 h⁻² sin² (π h x)` (the potential `V_d` of Appendix A.1
  with `h = 1/d`), `|V x − (4π² x² − (4π⁴/3) h² x⁴)| ≤ (8π⁶/45) h⁴ x⁶`.

The constant `2/45` is the sixth Taylor coefficient of `sin²`, so the bound is sharp as `z → 0`.
No Taylor theorem of Mathlib is used. What this file does NOT prove: the periodization (L3d), the
residual bound (L3e), and nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1 of the paper.
-/

noncomputable section

open Set

namespace BLT

/-- `|sin t| ≤ t` for `t ≥ 0`. -/
theorem abs_sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : |Real.sin t| ≤ t := by
  have h := abs_le_of_hasDerivAt_pow_bound (φ := Real.sin) (φ' := Real.cos) (C := 1) (h := t)
    (k := 0) (fun s => Real.hasDerivAt_sin s) Real.sin_zero
    (fun s _ => by simpa using Real.abs_cos_le_one s) t ⟨ht, le_rfl⟩
  simpa using h

/-- The chain `g, g′, g″, g‴, g⁗` for `g t = sin² t − t² + t⁴/3`. -/
def sinT0 : ℝ → ℝ := fun s => Real.sin s ^ 2 - s ^ 2 + s ^ 4 / 3
def sinT1 : ℝ → ℝ := fun s => 2 * Real.sin s * Real.cos s - 2 * s + 4 * s ^ 3 / 3
def sinT2 : ℝ → ℝ := fun s => 2 * Real.cos s ^ 2 - 2 * Real.sin s ^ 2 - 2 + 4 * s ^ 2
def sinT3 : ℝ → ℝ := fun s => -8 * Real.sin s * Real.cos s + 8 * s
def sinT4 : ℝ → ℝ := fun s => -8 * Real.cos s ^ 2 + 8 * Real.sin s ^ 2 + 8

lemma hasDerivAt_sinT0 (t : ℝ) : HasDerivAt sinT0 (sinT1 t) t := by
  show HasDerivAt (fun s => Real.sin s ^ 2 - s ^ 2 + s ^ 4 / 3)
    (2 * Real.sin t * Real.cos t - 2 * t + 4 * t ^ 3 / 3) t
  have e := (((Real.hasDerivAt_sin t).pow 2).sub (hasDerivAt_pow 2 t)).add
    ((hasDerivAt_pow 4 t).div_const 3)
  convert e using 1
  all_goals first
    | rfl
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; done)
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; ring1)
    | ring1
    | (norm_num; done)
    | (norm_num; ring1)
    | (simp only [id_eq, Pi.mul_apply]; ring1)

lemma hasDerivAt_sinT1 (t : ℝ) : HasDerivAt sinT1 (sinT2 t) t := by
  show HasDerivAt (fun s => 2 * Real.sin s * Real.cos s - 2 * s + 4 * s ^ 3 / 3)
    (2 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2 - 2 + 4 * t ^ 2) t
  have e := ((((Real.hasDerivAt_sin t).const_mul 2).mul (Real.hasDerivAt_cos t)).sub
    ((hasDerivAt_id t).const_mul 2)).add (((hasDerivAt_pow 3 t).const_mul 4).div_const 3)
  convert e using 1
  all_goals first
    | rfl
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; done)
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; ring1)
    | ring1
    | (norm_num; done)
    | (norm_num; ring1)
    | (simp only [id_eq, Pi.mul_apply]; ring1)

lemma hasDerivAt_sinT2 (t : ℝ) : HasDerivAt sinT2 (sinT3 t) t := by
  show HasDerivAt (fun s => 2 * Real.cos s ^ 2 - 2 * Real.sin s ^ 2 - 2 + 4 * s ^ 2)
    (-8 * Real.sin t * Real.cos t + 8 * t) t
  have e := (((((Real.hasDerivAt_cos t).pow 2).const_mul 2).sub
    (((Real.hasDerivAt_sin t).pow 2).const_mul 2)).sub_const 2).add
    ((hasDerivAt_pow 2 t).const_mul 4)
  convert e using 1
  all_goals first
    | rfl
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; done)
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; ring1)
    | ring1
    | (norm_num; done)
    | (norm_num; ring1)
    | (simp only [id_eq, Pi.mul_apply]; ring1)

lemma hasDerivAt_sinT3 (t : ℝ) : HasDerivAt sinT3 (sinT4 t) t := by
  show HasDerivAt (fun s => -8 * Real.sin s * Real.cos s + 8 * s)
    (-8 * Real.cos t ^ 2 + 8 * Real.sin t ^ 2 + 8) t
  have e := (((Real.hasDerivAt_sin t).const_mul (-8)).mul (Real.hasDerivAt_cos t)).add
    ((hasDerivAt_id t).const_mul 8)
  convert e using 1
  all_goals first
    | rfl
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; done)
    | (funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; ring1)
    | ring1
    | (norm_num; done)
    | (norm_num; ring1)
    | (simp only [id_eq, Pi.mul_apply]; ring1)

lemma abs_sinT4_le {s : ℝ} (hs : 0 ≤ s) : |sinT4 s| ≤ 16 * s ^ 2 := by
  have h1 := abs_sin_le_self_of_nonneg hs
  have h2 : Real.sin s ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_le_mul h1 h1 (abs_nonneg _) hs, sq_abs (Real.sin s)]
  have h3 : sinT4 s = 16 * Real.sin s ^ 2 := by
    have := Real.sin_sq_add_cos_sq s
    show -8 * Real.cos s ^ 2 + 8 * Real.sin s ^ 2 + 8 = 16 * Real.sin s ^ 2
    linarith
  rw [h3, abs_of_nonneg (by positivity)]
  linarith

/-- **L3c** for `z ≥ 0`. -/
theorem sin_sq_taylor_nonneg {z : ℝ} (hz : 0 ≤ z) :
    |Real.sin z ^ 2 - (z ^ 2 - z ^ 4 / 3)| ≤ 2 * z ^ 6 / 45 := by
  have z3 : sinT3 0 = 0 := by norm_num [sinT3]
  have z2 : sinT2 0 = 0 := by norm_num [sinT2]
  have z1 : sinT1 0 = 0 := by norm_num [sinT1]
  have z0 : sinT0 0 = 0 := by norm_num [sinT0]
  have b3 : ∀ s ∈ Icc (0 : ℝ) z, |sinT3 s| ≤ 16 / 3 * s ^ 3 := by
    intro s hs
    have h := abs_le_of_hasDerivAt_pow_bound (φ := sinT3) (φ' := sinT4) (C := 16) (h := z)
      (k := 2) hasDerivAt_sinT3 z3 (fun r hr => abs_sinT4_le hr.1) s hs
    convert h using 1
    all_goals first | (norm_num; done) | (push_cast; ring) | (norm_num; ring)
  have b2 : ∀ s ∈ Icc (0 : ℝ) z, |sinT2 s| ≤ 4 / 3 * s ^ 4 := by
    intro s hs
    have h := abs_le_of_hasDerivAt_pow_bound (φ := sinT2) (φ' := sinT3) (C := 16 / 3) (h := z)
      (k := 3) hasDerivAt_sinT2 z2 b3 s hs
    convert h using 1
    all_goals first | (norm_num; done) | (push_cast; ring) | (norm_num; ring)
  have b1 : ∀ s ∈ Icc (0 : ℝ) z, |sinT1 s| ≤ 4 / 15 * s ^ 5 := by
    intro s hs
    have h := abs_le_of_hasDerivAt_pow_bound (φ := sinT1) (φ' := sinT2) (C := 4 / 3) (h := z)
      (k := 4) hasDerivAt_sinT1 z1 b2 s hs
    convert h using 1
    all_goals first | (norm_num; done) | (push_cast; ring) | (norm_num; ring)
  have b0 : ∀ s ∈ Icc (0 : ℝ) z, |sinT0 s| ≤ 2 / 45 * s ^ 6 := by
    intro s hs
    have h := abs_le_of_hasDerivAt_pow_bound (φ := sinT0) (φ' := sinT1) (C := 4 / 15) (h := z)
      (k := 5) hasDerivAt_sinT0 z0 b1 s hs
    convert h using 1
    all_goals first | (norm_num; done) | (push_cast; ring) | (norm_num; ring)
  have h := b0 z ⟨hz, le_rfl⟩
  have e : sinT0 z = Real.sin z ^ 2 - (z ^ 2 - z ^ 4 / 3) := by
    show Real.sin z ^ 2 - z ^ 2 + z ^ 4 / 3 = _
    ring
  rw [e] at h
  linarith

/-- **L3c**: `|sin z ^ 2 − (z² − z⁴/3)| ≤ 2 z⁶ / 45` for every real `z`. -/
theorem sin_sq_taylor (z : ℝ) :
    |Real.sin z ^ 2 - (z ^ 2 - z ^ 4 / 3)| ≤ 2 * z ^ 6 / 45 := by
  rcases le_total 0 z with hz | hz
  · exact sin_sq_taylor_nonneg hz
  · have h := sin_sq_taylor_nonneg (neg_nonneg.mpr hz)
    have e2 : (-z) ^ 2 = z ^ 2 := by ring
    have e4 : (-z) ^ 4 = z ^ 4 := by ring
    have e6 : (-z) ^ 6 = z ^ 6 := by ring
    rw [Real.sin_neg, e2, e4, e6, neg_sq] at h
    exact h

/-- **L3c**, the potential: `|4 h⁻² sin² (π h x) − (4π² x² − (4π⁴/3) h² x⁴)| ≤ (8π⁶/45) h⁴ x⁶`. -/
theorem potential_taylor {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |4 / h ^ 2 * Real.sin (Real.pi * h * x) ^ 2 -
        (4 * Real.pi ^ 2 * x ^ 2 - 4 * Real.pi ^ 4 / 3 * h ^ 2 * x ^ 4)| ≤
      8 * Real.pi ^ 6 / 45 * h ^ 4 * x ^ 6 := by
  have hb := sin_sq_taylor (Real.pi * h * x)
  have hne : h ≠ 0 := hh.ne'
  have hc : (0 : ℝ) < 4 / h ^ 2 := by positivity
  have key : 4 / h ^ 2 * Real.sin (Real.pi * h * x) ^ 2 -
      (4 * Real.pi ^ 2 * x ^ 2 - 4 * Real.pi ^ 4 / 3 * h ^ 2 * x ^ 4) =
      4 / h ^ 2 * (Real.sin (Real.pi * h * x) ^ 2 -
        ((Real.pi * h * x) ^ 2 - (Real.pi * h * x) ^ 4 / 3)) := by
    first | (field_simp; ring) | field_simp | ring
  have fin : 4 / h ^ 2 * (2 * (Real.pi * h * x) ^ 6 / 45) =
      8 * Real.pi ^ 6 / 45 * h ^ 4 * x ^ 6 := by
    first | (field_simp; ring) | field_simp | ring
  rw [key, abs_mul, abs_of_pos hc, ← fin]
  exact mul_le_mul_of_nonneg_left hb hc.le

end BLT

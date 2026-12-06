module

public import BLTAudit.Basic
public import BLTAudit.MinMaxSecond
public import BLTAudit.OscillatorReal
public import BLTAudit.OscillatorGapCond
public import BLTAudit.QuasimodeReal
public import BLTAudit.GroundState
public import BLTAudit.QuasimodeApprox

@[expose] public section

/-!
# L5b3. The statement of L5b under the lower limits

Let `b₀ = oscB0 d` be Mathlib's unit eigenvector of `oscQR d = d² G_{d²}` (L4e1) for the lowest
eigenvalue `λ₀,d = oscLam0 d`, and `oscB0s d = ± b₀` with the sign making `⟪± b₀, w_d⟫ ≥ 0`, where
`w_d = quasiWR d` is the normalized real quasimode (L5b1, L5b2).

Proved here:
* `inner_oscQR_self`: `⟪u, oscQR d u⟫ = d² quadR u`;
* `inner_oscB0_self`, `inner_oscB0s_self`: `⟪± b₀, oscQR d (± b₀)⟫ = λ₀,d`;
* `isGround_oscB0s`: `± b₀` minimizes `quadR` on the real unit sphere (`IsGround`, D4c), by
  `lowest_mul_norm_sq_le` (L4c);
* `quasiVR_pos`, `quasiWR_pos`: every entry of `v_d` and of `w_d` is strictly positive;
* `oscB0s_eq_ground`: for EVERY `d` with `d² ≠ 0` and every positive minimizer `w` (as given by
  `ground_state`, D4c, which also shows it exists and is unique), `± b₀ = w`: `isGround_unique` gives
  `± b₀ = ± w`, and the sign `−` would make `⟪± b₀, w_d⟫ < 0`;
* `sampledNorm_sqrt_mul`: `‖√d · x‖_d = ‖x‖` (the rescaling to `‖·‖_d`-unit vectors);
* `ground_approx` (L5b3): FROM the named hypothesis `OscLowerLimitsHyp` (L4h1), there are `C ≥ 0` and
  `D` such that for odd `d ≥ D` and the positive minimizer `w`: `‖w_d − w‖ ≤ C h⁴` (`h = 1/d`), and,
  with `h_d = √d · w` and `√d · w_d` the `‖·‖_d`-unit vectors, `‖h_d − √d · w_d‖_d ≤ C h⁴`.

NOT proved here: the lower limits `OscLowerLimitsHyp` are ASSUMED (proving them is L4h2, which needs
the compactness step L4g); removing them is L5b4. Nothing here proves L5b unconditionally, nor
[HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Finset

theorem inner_oscQR_self (d : ℕ) [NeZero (d * d)] (u : EuclideanSpace ℝ (ZMod (d * d))) :
    inner ℝ u (oscQR d u) = (d : ℝ) ^ 2 * quadR (fun j => u j) := by
  rw [quadR_eq_sum_mul_gStdR, PiLp.inner_apply, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [RCLike.inner_apply, conj_trivial, oscQR_apply]
  ring

theorem inner_oscB0_self (d : ℕ) [NeZero (d * d)] :
    inner ℝ (oscB0 d) (oscQR d (oscB0 d)) = oscLam0 d := by
  have h' : inner ℝ (oscB0 d) (oscQR d (oscB0 d)) =
      (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) (oscI0 d) * inner ℝ (oscB0 d) (oscB0 d) :=
    inner_eigvec_apply (oscQR_isSymmetric d) (finrank_oscR d) (oscI0 d) (oscB0 d)
  have h1 : inner ℝ (oscB0 d) (oscB0 d) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_oscB0, one_pow]
  have h2 : (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) (oscI0 d) = oscLam0 d := rfl
  rw [h', h1, mul_one, h2]

theorem inner_oscB0s_self (d : ℕ) [NeZero (d * d)] :
    inner ℝ (oscB0s d) (oscQR d (oscB0s d)) = oscLam0 d := by
  by_cases hc : 0 ≤ inner ℝ (oscB0 d) (quasiWR d)
  · rw [oscB0s, if_pos hc]
    exact inner_oscB0_self d
  · rw [oscB0s, if_neg hc, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact inner_oscB0_self d

/-- `± b₀` minimizes `quadR` on the real unit sphere. -/
theorem isGround_oscB0s (d : ℕ) [NeZero (d * d)] : IsGround (fun j => oscB0s d j) := by
  have hd : d ≠ 0 := fun h => NeZero.ne (d * d) (by rw [h, zero_mul])
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd0 2
  have h1 : 1 ≤ d * d := Nat.pos_of_ne_zero (NeZero.ne (d * d))
  refine ⟨?_, fun u hu => ?_⟩
  · show ∑ j, oscB0s d j ^ 2 = 1
    have hs := norm_sq_eq_sum_sq (oscB0s d)
    rw [norm_oscB0s, one_pow] at hs
    exact hs.symm
  · have hlow : oscLam0 d * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (ZMod (d * d)))‖ ^ 2 ≤
        inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (ZMod (d * d))) (oscQR d (WithLp.toLp 2 u)) :=
      lowest_mul_norm_sq_le (oscQR_isSymmetric d) (finrank_oscR d) h1 _
    have hn : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (ZMod (d * d)))‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_sq]
      exact hu
    rw [hn, mul_one, inner_oscQR_self] at hlow
    have hlow' : oscLam0 d ≤ (d : ℝ) ^ 2 * quadR u := hlow
    have hb := inner_oscB0s_self d
    rw [inner_oscQR_self] at hb
    have key : (d : ℝ) ^ 2 * quadR (fun j => oscB0s d j) ≤ (d : ℝ) ^ 2 * quadR u := by
      linarith
    exact le_of_mul_le_mul_left key hd2

theorem quasiVR_pos (d : ℕ) [NeZero (d * d)] (j : ZMod (d * d)) : 0 < quasiVR d j := by
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact absurd (by rw [h, zero_mul] : d * d = 0) (NeZero.ne (d * d))
    · exact h
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hh0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hh1 : 1 / (d : ℝ) ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hdR
      | exact (div_le_one hd0).mpr hdR
  have hle := quasiU_le_periodize hd j.val (ZMod.val_lt j)
  first
    | rw [ZMod.natCast_zmod_val] at hle
    | simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at hle
  have hpos : 0 < quasiU (1 / (d : ℝ)) ((j.val : ℝ) / d) := by
    have h1 : 0 < oscPhi ((j.val : ℝ) / d) := Real.exp_pos _
    linarith [quasiU_ge_half hh0 hh1 ((j.val : ℝ) / d)]
  exact lt_of_lt_of_le hpos hle

theorem quasiWR_pos (d : ℕ) [NeZero (d * d)] (j : ZMod (d * d)) : 0 < quasiWR d j := by
  have h1 := quasiVR_pos d j
  have h0 : quasiVR d j ^ 2 ≤ ‖quasiVR d‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    exact single_le_sum (f := fun i => quasiVR d i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  have hv : 0 < ‖quasiVR d‖ := by
    by_contra hn
    have hz : ‖quasiVR d‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    rw [hz] at h0
    have h2 := pow_pos h1 2
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  have e : quasiWR d j = ‖quasiVR d‖⁻¹ * quasiVR d j := by
    first
      | rfl
      | simp only [quasiWR, PiLp.smul_apply, smul_eq_mul]
  rw [e]
  exact mul_pos (inv_pos.mpr hv) h1

/-- `± b₀` is the positive minimizer of D4c. -/
theorem oscB0s_eq_ground (d : ℕ) [NeZero (d * d)] {w : ZMod (d * d) → ℝ} (hw : IsGround w)
    (hpos : ∀ j, 0 < w j) : oscB0s d = WithLp.toLp 2 w := by
  rcases isGround_unique (isGround_oscB0s d) hw with h | h
  · refine PiLp.ext (fun j => ?_)
    exact congrFun h j
  · exfalso
    have hin := inner_oscB0s_nonneg d
    have e : inner ℝ (oscB0s d) (quasiWR d) = -∑ j, w j * quasiWR d j := by
      rw [PiLp.inner_apply, ← sum_neg_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      have hj : oscB0s d j = -w j := congrFun h j
      rw [hj]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hs : 0 < ∑ j, w j * quasiWR d j :=
      sum_pos (fun j _ => mul_pos (hpos j) (quasiWR_pos d j)) ⟨0, mem_univ _⟩
    linarith

/-- `‖√d · x‖_d = ‖x‖`. -/
theorem sampledNorm_sqrt_mul (d : ℕ) [NeZero (d * d)] (x : EuclideanSpace ℝ (ZMod (d * d))) :
    sampledNorm d (fun j => ((Real.sqrt (d : ℝ) * x j : ℝ) : ℂ)) = ‖x‖ := by
  have hd : d ≠ 0 := fun h => NeZero.ne (d * d) (by rw [h, zero_mul])
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  show Real.sqrt (1 / (d : ℝ) * ∑ j : ZMod (d * d), ‖((Real.sqrt (d : ℝ) * x j : ℝ) : ℂ)‖ ^ 2) = ‖x‖
  have e : ∑ j : ZMod (d * d), ‖((Real.sqrt (d : ℝ) * x j : ℝ) : ℂ)‖ ^ 2 = (d : ℝ) * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [e, ← mul_assoc, one_div, inv_mul_cancel₀ hd0, one_mul, Real.sqrt_sq (norm_nonneg x)]

/-- **L5b3**, from the named hypothesis `OscLowerLimitsHyp` (assumed, not proved): the positive
minimizer `w` of D4c equals `± b₀`, and `‖w_d − w‖ ≤ C h⁴`, also after rescaling to `‖·‖_d`. -/
theorem ground_approx (h : OscLowerLimitsHyp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d →
      ∀ w : ZMod (d * d) → ℝ, IsGround w → (∀ j, 0 < w j) →
        oscB0s d = WithLp.toLp 2 w ∧
        ‖quasiWR d - WithLp.toLp 2 w‖ ≤ C * (1 / (d : ℝ)) ^ 4 ∧
        sampledNorm d (fun j => ((Real.sqrt (d : ℝ) * (w j - quasiWR d j) : ℝ) : ℂ)) ≤
          C * (1 / (d : ℝ)) ^ 4 := by
  obtain ⟨C, hC0, D, hD⟩ := quasimode_approx h
  refine ⟨C, hC0, D, fun d _ hodd hd w hw hpos => ?_⟩
  have he := oscB0s_eq_ground d hw hpos
  have hb := hD d hodd hd
  rw [he] at hb
  refine ⟨he, hb, ?_⟩
  have hx : (fun j => ((Real.sqrt (d : ℝ) * (w j - quasiWR d j) : ℝ) : ℂ)) =
      fun j => ((Real.sqrt (d : ℝ) * (WithLp.toLp 2 w - quasiWR d) j : ℝ) : ℂ) := by
    funext j
    first
      | rfl
      | simp only [PiLp.sub_apply, PiLp.toLp_apply]
  rw [hx, sampledNorm_sqrt_mul, norm_sub_rev]
  exact hb

end BLT

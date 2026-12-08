module

public import BLTAudit.OscillatorGapCond
public import BLTAudit.OscillatorContinuumGap

@[expose] public section

/-!
# L4h2e (first file). The lower limits from the transfer of grid vectors

With `μ` Mathlib's eigenvalues of the real operator `oscQR d` (L4e1), sorted decreasingly,
`λ₀,d = oscLam0 d = μ ⟨d² − 1, _⟩` and `λ₁,d = oscLam1 d = μ ⟨d² − 2, _⟩` (L4h1), and
`q₀ u = oscContinuumForm u = ∫ u′² + 4π² x² u²` (L4f).

`OscTransferHyp` is the named hypothesis of L4h2d: for every `ε > 0` and all large `d` there is a
linear map `T` from real grid vectors to real `C¹` functions with compact support (the test class of
L4f4) with
`q₀ (T b) ≤ (1/d) (⟪b, Q b⟫ + ε (‖b‖² + ⟪b, Q b⟫))` and `∫ (T b)² ≥ (1/d) (‖b‖² − ε (‖b‖² + ⟪b, Q b⟫))`,
where `Q = oscQR d`. It is proved in `BLTAudit/OscillatorTransfer.lean`.

Proved here: `osc_lower_limits_of_transfer`, `OscTransferHyp → OscLowerLimitsHyp`. Given `ε > 0`,
take `e = ε / (6π + 1)²` in the transfer, and let `b₀, b₁` be the orthonormal eigenvectors of `λ₀,d`
and `λ₁,d`.
* `oscLowerT_lam0`: L4f4 (`2π ∫ u² ≤ q₀ u`) on `u = T b₀` gives `2π (1 − e (1 + λ₀)) ≤ λ₀ + e (1 + λ₀)`,
  hence `λ₀,d ≥ 2π − ε`.
* `oscLowerT_lam1`: with `a_i = ∫ T b_i · oscPhi`, a nonzero `c = α b₀ + β b₁` with `α a₀ + β a₁ = 0`
  has `∫ T c · oscPhi = 0` (linearity of `T`), so L4f4 (`6π ∫ u² ≤ q₀ u` under Gaussian orthogonality)
  applies to `u = T c`; with `⟪c, Q c⟫ = α² λ₀ + β² λ₁ ≤ λ₁ ‖c‖²` it gives `λ₁,d ≥ 6π − ε`.
* `oscLowerT_arith`, `oscLowerT_scaled`: the arithmetic common to both.
The bounds hold for every large `d`, odd or not.

Not proved here: `OscTransferHyp` itself (L4h2d, `BLTAudit/OscillatorTransfer.lean`), so the lower
limits are not yet proved in this file; the compactness and lower semicontinuity step L4g3 is neither
used nor proved; nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- Named hypothesis: grid vectors transfer linearly to the continuum test class of L4f4,
with relative errors `ε` for large `d`. Proved in `BLTAudit/OscillatorTransfer.lean`. -/
def OscTransferHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], D ≤ d →
    ∃ T : EuclideanSpace ℝ (ZMod (d * d)) →ₗ[ℝ] (ℝ → ℝ), ∀ b : EuclideanSpace ℝ (ZMod (d * d)),
      ContDiff ℝ 1 (T b) ∧ HasCompactSupport (T b) ∧
      oscContinuumForm (T b) ≤
        1 / (d : ℝ) * (inner ℝ b (oscQR d b) + ε * (‖b‖ ^ 2 + inner ℝ b (oscQR d b))) ∧
      1 / (d : ℝ) * (‖b‖ ^ 2 - ε * (‖b‖ ^ 2 + inner ℝ b (oscQR d b))) ≤ ∫ x, (T b x) ^ 2

/-- The arithmetic of the lower limits: from `K (s − e (s + q)) ≤ q + e (s + q)`, `q ≤ L s`, `s > 0`
and `e (6π + 1)² ≤ ε`, `K − ε ≤ L` (for `0 ≤ K ≤ 6π`). -/
theorem oscLowerT_arith {K L s q e ε : ℝ} (hK : 0 ≤ K) (hK6 : K ≤ 6 * π) (he : 0 ≤ e)
    (heε : e * (6 * π + 1) ^ 2 ≤ ε) (hs : 0 < s) (hq : q ≤ L * s)
    (H : K * (s - e * (s + q)) ≤ q + e * (s + q)) : K - ε ≤ L := by
  have hKe : 0 ≤ (K + 1) * e := mul_nonneg (by linarith) he
  have hpos : 0 ≤ 1 + (K + 1) * e := by linarith
  have h1 : (K - (K + 1) * e) * s ≤ (1 + (K + 1) * e) * q := by linarith
  have h2 : (1 + (K + 1) * e) * q ≤ (1 + (K + 1) * e) * (L * s) :=
    mul_le_mul_of_nonneg_left hq hpos
  have h3 : (K - (K + 1) * e) * s ≤ ((1 + (K + 1) * e) * L) * s := by linarith
  have h4 : K - (K + 1) * e ≤ (1 + (K + 1) * e) * L := le_of_mul_le_mul_right h3 hs
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ e * (6 * π + 1) ^ 2 := mul_nonneg he (sq_nonneg _)
    linarith
  by_cases hLK : K ≤ L
  · linarith
  · have hLK' : L < K := not_le.mp hLK
    have h5 : (K + 1) * e * (1 + L) ≤ (K + 1) * e * (1 + K) :=
      mul_le_mul_of_nonneg_left (by linarith) hKe
    have hK1 : 0 ≤ K + 1 := by linarith
    have h6 : (K + 1) ^ 2 ≤ (6 * π + 1) ^ 2 := pow_le_pow_left₀ hK1 (by linarith) 2
    have h7 : e * (K + 1) ^ 2 ≤ e * (6 * π + 1) ^ 2 := mul_le_mul_of_nonneg_left h6 he
    linarith

/-- Multiplying the two transfer bounds through by `d`: if `(1/d) (s − e (s + q)) ≤ I`,
`F ≤ (1/d) (q + e (s + q))` and `K I ≤ F` with `K ≥ 0`, then `K (s − e (s + q)) ≤ q + e (s + q)`. -/
theorem oscLowerT_scaled {d : ℕ} (hd : 1 ≤ d) {K e s q I F : ℝ} (hK : 0 ≤ K)
    (hI : 1 / (d : ℝ) * (s - e * (s + q)) ≤ I) (hF : F ≤ 1 / (d : ℝ) * (q + e * (s + q)))
    (hKI : K * I ≤ F) : K * (s - e * (s + q)) ≤ q + e * (s + q) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hh : 0 < 1 / (d : ℝ) := one_div_pos.mpr hdpos
  have h1 : K * (1 / (d : ℝ) * (s - e * (s + q))) ≤ K * I := mul_le_mul_of_nonneg_left hI hK
  have h2 : 1 / (d : ℝ) * (K * (s - e * (s + q))) ≤ 1 / (d : ℝ) * (q + e * (s + q)) := by
    have e1 : 1 / (d : ℝ) * (K * (s - e * (s + q))) = K * (1 / (d : ℝ) * (s - e * (s + q))) := by
      ring
    rw [e1]
    linarith
  exact le_of_mul_le_mul_left h2 hh

/-- A `C¹` function with compact support times `oscPhi` is integrable. -/
theorem oscLowerT_integrable_mul_oscPhi (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) : MeasureTheory.Integrable (fun x => u x * oscPhi x) := by
  have hphi : Continuous oscPhi :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_oscPhi x).continuousAt)
  change MeasureTheory.Integrable (u * oscPhi)
  exact (hu.continuous.mul hphi).integrable_of_hasCompactSupport hs.mul_right

/-- For any two reals `a₀, a₁` there is `(α, β) ≠ 0` with `α a₀ + β a₁ = 0`. -/
theorem oscLowerT_orth_coeffs (a₀ a₁ : ℝ) :
    ∃ α β : ℝ, α * a₀ + β * a₁ = 0 ∧ 0 < α ^ 2 + β ^ 2 := by
  by_cases ha : a₀ = 0 ∧ a₁ = 0
  · refine ⟨0, 1, ?_, by norm_num⟩
    simp only [ha.1, ha.2, zero_mul, mul_zero, add_zero]
  · refine ⟨a₁, -a₀, by ring, ?_⟩
    rcases not_and_or.mp ha with h0 | h1
    · have h : 0 < a₀ ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg a₁]
    · have h : 0 < a₁ ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg a₀]

/-- **L4h2e**, `λ₀`: a unit vector `b₀` with `⟪b₀, Q x⟫ = L₀ ⟪b₀, x⟫` whose transfer satisfies the bounds
of `OscTransferHyp` (with `e (6π + 1)² ≤ ε`) has `L₀ ≥ 2π − ε`. -/
theorem oscLowerT_lam0 {d : ℕ} [NeZero (d * d)] (hd : 1 ≤ d) {e ε L₀ : ℝ} (he : 0 ≤ e)
    (heε : e * (6 * π + 1) ^ 2 ≤ ε) (T : EuclideanSpace ℝ (ZMod (d * d)) →ₗ[ℝ] (ℝ → ℝ))
    (b₀ : EuclideanSpace ℝ (ZMod (d * d)))
    (hb : ContDiff ℝ 1 (T b₀) ∧ HasCompactSupport (T b₀) ∧
      oscContinuumForm (T b₀) ≤
        1 / (d : ℝ) * (inner ℝ b₀ (oscQR d b₀) + e * (‖b₀‖ ^ 2 + inner ℝ b₀ (oscQR d b₀))) ∧
      1 / (d : ℝ) * (‖b₀‖ ^ 2 - e * (‖b₀‖ ^ 2 + inner ℝ b₀ (oscQR d b₀))) ≤ ∫ x, (T b₀ x) ^ 2)
    (h00 : inner ℝ b₀ b₀ = 1) (hQ0 : ∀ x, inner ℝ b₀ (oscQR d x) = L₀ * inner ℝ b₀ x) :
    2 * π - ε ≤ L₀ := by
  obtain ⟨hc, hs, hF, hI⟩ := hb
  have hK : 2 * π * (∫ x, (T b₀ x) ^ 2) ≤ oscContinuumForm (T b₀) :=
    (osc_continuum_test_bounds (T b₀) hc hs).1
  have H := oscLowerT_scaled hd (by positivity : (0 : ℝ) ≤ 2 * π) hI hF hK
  have hn : ‖b₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact h00
  have hs' : 0 < ‖b₀‖ ^ 2 := by
    rw [hn]
    exact one_pos
  have hq' : inner ℝ b₀ (oscQR d b₀) ≤ L₀ * ‖b₀‖ ^ 2 := le_of_eq (by rw [hQ0 b₀, hn, h00])
  have hK6 : 2 * π ≤ 6 * π := by linarith [pi_pos]
  exact oscLowerT_arith (by positivity) hK6 he heε hs' hq' H

/-- `T (α b₀ + β b₁) x = α T b₀ x + β T b₁ x`. -/
theorem oscLowerT_apply_comb {d : ℕ} [NeZero (d * d)]
    (T : EuclideanSpace ℝ (ZMod (d * d)) →ₗ[ℝ] (ℝ → ℝ)) (b₀ b₁ : EuclideanSpace ℝ (ZMod (d * d)))
    (α β x : ℝ) : T (α • b₀ + β • b₁) x = α * T b₀ x + β * T b₁ x := by
  first
    | (simp only [LinearMap.map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> done)
    | (rw [LinearMap.map_add T, LinearMap.map_smul T, LinearMap.map_smul T] <;> rfl)
    | simp [LinearMap.map_add, LinearMap.map_smul]

/-- `∫ T (α b₀ + β b₁) · oscPhi = α ∫ T b₀ · oscPhi + β ∫ T b₁ · oscPhi`. -/
theorem oscLowerT_integral_comb {d : ℕ} [NeZero (d * d)]
    (T : EuclideanSpace ℝ (ZMod (d * d)) →ₗ[ℝ] (ℝ → ℝ)) (b₀ b₁ : EuclideanSpace ℝ (ZMod (d * d)))
    (α β : ℝ) (hI0 : MeasureTheory.Integrable (fun x => T b₀ x * oscPhi x))
    (hI1 : MeasureTheory.Integrable (fun x => T b₁ x * oscPhi x)) :
    ∫ x, T (α • b₀ + β • b₁) x * oscPhi x =
      α * (∫ x, T b₀ x * oscPhi x) + β * (∫ x, T b₁ x * oscPhi x) := by
  have hpt : (fun x => T (α • b₀ + β • b₁) x * oscPhi x) =
      fun x => α * (T b₀ x * oscPhi x) + β * (T b₁ x * oscPhi x) := by
    funext x
    rw [oscLowerT_apply_comb T b₀ b₁ α β x]
    ring
  rw [hpt, MeasureTheory.integral_add (hI0.const_mul α) (hI1.const_mul β),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- **L4h2e**, `λ₁`: for orthonormal `b₀, b₁` with `⟪b_i, Q x⟫ = L_i ⟪b_i, x⟫` and `L₀ ≤ L₁`, and a
transfer `T` with the bounds of `OscTransferHyp` (with `e (6π + 1)² ≤ ε`), `L₁ ≥ 6π − ε`. -/
theorem oscLowerT_lam1 {d : ℕ} [NeZero (d * d)] (hd : 1 ≤ d) {e ε L₀ L₁ : ℝ} (he : 0 ≤ e)
    (heε : e * (6 * π + 1) ^ 2 ≤ ε) (T : EuclideanSpace ℝ (ZMod (d * d)) →ₗ[ℝ] (ℝ → ℝ))
    (hT : ∀ b : EuclideanSpace ℝ (ZMod (d * d)),
      ContDiff ℝ 1 (T b) ∧ HasCompactSupport (T b) ∧
      oscContinuumForm (T b) ≤
        1 / (d : ℝ) * (inner ℝ b (oscQR d b) + e * (‖b‖ ^ 2 + inner ℝ b (oscQR d b))) ∧
      1 / (d : ℝ) * (‖b‖ ^ 2 - e * (‖b‖ ^ 2 + inner ℝ b (oscQR d b))) ≤ ∫ x, (T b x) ^ 2)
    (b₀ b₁ : EuclideanSpace ℝ (ZMod (d * d)))
    (h00 : inner ℝ b₀ b₀ = 1) (h11 : inner ℝ b₁ b₁ = 1) (h01 : inner ℝ b₀ b₁ = 0)
    (hQ0 : ∀ x, inner ℝ b₀ (oscQR d x) = L₀ * inner ℝ b₀ x)
    (hQ1 : ∀ x, inner ℝ b₁ (oscQR d x) = L₁ * inner ℝ b₁ x)
    (hL : L₀ ≤ L₁) : 6 * π - ε ≤ L₁ := by
  have h10 : inner ℝ b₁ b₀ = 0 := by
    rw [real_inner_comm]
    exact h01
  have hI0 : MeasureTheory.Integrable (fun x => T b₀ x * oscPhi x) :=
    oscLowerT_integrable_mul_oscPhi (T b₀) (hT b₀).1 (hT b₀).2.1
  have hI1 : MeasureTheory.Integrable (fun x => T b₁ x * oscPhi x) :=
    oscLowerT_integrable_mul_oscPhi (T b₁) (hT b₁).1 (hT b₁).2.1
  obtain ⟨α, β, hαβ, hs⟩ :=
    oscLowerT_orth_coeffs (∫ x, T b₀ x * oscPhi x) (∫ x, T b₁ x * oscPhi x)
  have hint : ∫ x, T (α • b₀ + β • b₁) x * oscPhi x = 0 := by
    rw [oscLowerT_integral_comb T b₀ b₁ α β hI0 hI1]
    exact hαβ
  obtain ⟨hc1, hcs, hF, hI⟩ := hT (α • b₀ + β • b₁)
  have hK : 6 * π * (∫ x, (T (α • b₀ + β • b₁) x) ^ 2) ≤ oscContinuumForm (T (α • b₀ + β • b₁)) :=
    (osc_continuum_test_bounds (T (α • b₀ + β • b₁)) hc1 hcs).2 hint
  have H := oscLowerT_scaled hd (by positivity : (0 : ℝ) ≤ 6 * π) hI hF hK
  have hb0c : inner ℝ b₀ (α • b₀ + β • b₁) = α := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h00, h01]
    ring
  have hb1c : inner ℝ b₁ (α • b₀ + β • b₁) = β := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h10, h11]
    ring
  have hnorm : ‖α • b₀ + β • b₁‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hb0c, hb1c]
    ring
  have hq : inner ℝ (α • b₀ + β • b₁) (oscQR d (α • b₀ + β • b₁)) = α ^ 2 * L₀ + β ^ 2 * L₁ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hQ0, hQ1, hb0c, hb1c]
    ring
  have hqle : α ^ 2 * L₀ + β ^ 2 * L₁ ≤ L₁ * (α ^ 2 + β ^ 2) := by
    have := mul_le_mul_of_nonneg_left hL (sq_nonneg α)
    linarith
  have hs' : 0 < ‖α • b₀ + β • b₁‖ ^ 2 := by
    rw [hnorm]
    exact hs
  have hq' : inner ℝ (α • b₀ + β • b₁) (oscQR d (α • b₀ + β • b₁)) ≤
      L₁ * ‖α • b₀ + β • b₁‖ ^ 2 := by
    rw [hq, hnorm]
    exact hqle
  have hK0 : (0 : ℝ) ≤ 6 * π := by positivity
  exact oscLowerT_arith hK0 le_rfl he heε hs' hq' H

/-- **L4h2e**, the lower limits from the transfer: `OscTransferHyp` implies `OscLowerLimitsHyp`.
For every `ε > 0` and every `d ≥ max D 2` (odd or not), `λ₀,d ≥ 2π − ε` (L4f4 on `T b₀`) and
`λ₁,d ≥ 6π − ε` (L4f4 on the combination of `T b₀`, `T b₁` orthogonal to `oscPhi`). -/
theorem osc_lower_limits_of_transfer (h : OscTransferHyp) : OscLowerLimitsHyp := by
  intro ε hε
  have hden : (0 : ℝ) < (6 * π + 1) ^ 2 := by positivity
  have he : 0 < ε / (6 * π + 1) ^ 2 := div_pos hε hden
  have heε : ε / (6 * π + 1) ^ 2 * (6 * π + 1) ^ 2 ≤ ε :=
    le_of_eq (div_mul_cancel₀ ε hden.ne')
  obtain ⟨D, hD⟩ := h (ε / (6 * π + 1) ^ 2) he
  refine ⟨max D 2, fun d _ _ hd => ?_⟩
  have hDd : D ≤ d := le_trans (le_max_left D 2) hd
  have h2d : 2 ≤ d := le_trans (le_max_right D 2) hd
  have hd1 : 1 ≤ d := by omega
  have h2 : 2 ≤ d * d := by
    have := Nat.mul_le_mul h2d h2d
    omega
  obtain ⟨T, hT⟩ := hD d hDd
  have hON := ((oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d)).orthonormal
  have hself : ∀ i : Fin (d * d),
      inner ℝ ((oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d) i)
        ((oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d) i) = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hON.1 i, one_pow]
  have hne : (⟨d * d - 1, by omega⟩ : Fin (d * d)) ≠ ⟨d * d - 2, by omega⟩ := by
    intro hEq
    have hv : d * d - 1 = d * d - 2 := congrArg Fin.val hEq
    omega
  have hle : (⟨d * d - 2, by omega⟩ : Fin (d * d)) ≤ ⟨d * d - 1, by omega⟩ := by
    rw [Fin.le_iff_val_le_val]
    show d * d - 2 ≤ d * d - 1
    omega
  have hl0 : 2 * π - ε ≤
      (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) ⟨d * d - 1, by omega⟩ :=
    oscLowerT_lam0 hd1 he.le heε T
      ((oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d) ⟨d * d - 1, by omega⟩)
      (hT _) (hself _) (inner_eigvec_apply (oscQR_isSymmetric d) (finrank_oscR d) _)
  have hl1 : 6 * π - ε ≤
      (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) ⟨d * d - 2, by omega⟩ :=
    oscLowerT_lam1 hd1 he.le heε T hT
      ((oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d) ⟨d * d - 1, by omega⟩)
      ((oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d) ⟨d * d - 2, by omega⟩)
      (hself _) (hself _) (hON.2 hne)
      (inner_eigvec_apply (oscQR_isSymmetric d) (finrank_oscR d) _)
      (inner_eigvec_apply (oscQR_isSymmetric d) (finrank_oscR d) _)
      ((oscQR_isSymmetric d).eigenvalues_antitone (finrank_oscR d) hle)
  unfold oscLam0 oscLam1
  exact ⟨hl0, hl1⟩

end BLT

end

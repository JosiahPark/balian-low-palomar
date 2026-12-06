module

public import BLTAudit.Basic
public import BLTAudit.MinMaxSecond
public import BLTAudit.OscillatorReal
public import BLTAudit.OscillatorUpper

@[expose] public section

/-!
# L4h1. The gap of `Q_d` from the lower limits, as a named hypothesis

With `μ` Mathlib's eigenvalues of the real operator `oscQR d` (L4e1), sorted decreasingly, write
`λ₀,d = oscLam0 d = μ ⟨d² − 1, _⟩` and `λ₁,d = oscLam1 d = μ ⟨d² − 2, _⟩` (as in L4e2).

`OscLowerLimitsHyp` is the named hypothesis: for every `ε > 0`, for all large odd `d`,
`λ₀,d ≥ 2π − ε` and `λ₁,d ≥ 6π − ε`.

Proved here, from `OscLowerLimitsHyp` together with the proved upper bounds `lowest_upper` and
`second_upper` (L4e2):
* `oscLam0_conv`, `oscLam1_conv`: `|λ₀,d − 2π| ≤ ε` and `|λ₁,d − 6π| ≤ ε` for all large odd `d`;
  `oscLam0_tendsto`, `oscLam1_tendsto`: the same as limits of `k ↦ λ_{0/1, 2k+1}`;
* `osc_gap_of_lower`: there is `D` with `λ₀,d + 2π ≤ μ i` for every odd `d ≥ D` and every
  `i ≠ ⟨d² − 1, _⟩`, i.e. the gap hypothesis of `eigvec_approx` (L5a) with `Λ = λ₀,d`, `δ = 2π`.

NOT proved here: the lower limits themselves. `OscLowerLimitsHyp` is ASSUMED; proving it is L4h2
(it needs the compactness step L4g and an extension of L4f4 to the limit class). Nothing here
proves L4, [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- `λ₀,d`, the lowest eigenvalue of `oscQR d`. -/
def oscLam0 (d : ℕ) [NeZero (d * d)] : ℝ :=
  (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) ⟨d * d - 1, by
    have := Nat.pos_of_ne_zero (NeZero.ne (d * d)); omega⟩

/-- `λ₁,d`, the second lowest eigenvalue of `oscQR d`. -/
def oscLam1 (d : ℕ) [NeZero (d * d)] : ℝ :=
  (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) ⟨d * d - 2, by
    have := Nat.pos_of_ne_zero (NeZero.ne (d * d)); omega⟩

/-- The named hypothesis of L4h1 (not proved here; it is L4h2): the lower limits along odd `d`. -/
def OscLowerLimitsHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d →
    2 * π - ε ≤ oscLam0 d ∧ 6 * π - ε ≤ oscLam1 d

instance neZero_odd_sq (k : ℕ) : NeZero ((2 * k + 1) * (2 * k + 1)) :=
  ⟨mul_ne_zero (by omega) (by omega)⟩

theorem oscLam0_upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], 1 ≤ d →
    oscLam0 d ≤ 2 * π + C * (1 / (d : ℝ)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := lowest_upper
  exact ⟨C, hC0, fun d _ hd => hC d hd⟩

theorem oscLam1_upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], psiThreshold ≤ d →
    oscLam1 d ≤ 6 * π + C * (1 / (d : ℝ)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := second_upper
  exact ⟨C, hC0, fun d _ hd => hC d hd⟩

/-- `C h² ≤ ε` once `d ≥ ⌈C/ε⌉₊ + 1`. -/
theorem mul_inv_sq_le_of_ceil {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (d : ℕ) (hd : ⌈C / ε⌉₊ + 1 ≤ d) :
    C * (1 / (d : ℝ)) ^ 2 ≤ ε := by
  have h1 : C / ε ≤ (⌈C / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈C / ε⌉₊ : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ (⌈C / ε⌉₊ : ℝ) := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have h3 : C ≤ (⌈C / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp h1
  have h4 : (⌈C / ε⌉₊ : ℝ) * ε ≤ ε * d := by nlinarith
  have h5 : ε * (d : ℝ) ≤ ε * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
  have e : C * (1 / (d : ℝ)) ^ 2 = C / (d : ℝ) ^ 2 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- **L4h1**, `λ₀,d → 2π` along odd `d`, from `OscLowerLimitsHyp` and `lowest_upper`. -/
theorem oscLam0_conv (h : OscLowerLimitsHyp) : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ,
    ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d → |oscLam0 d - 2 * π| ≤ ε := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := oscLam0_upper
  obtain ⟨D₁, hD₁⟩ := h ε hε
  refine ⟨max D₁ (⌈C / ε⌉₊ + 1), fun d _ hodd hd => ?_⟩
  have hm1 := le_max_left D₁ (⌈C / ε⌉₊ + 1)
  have hm2 := le_max_right D₁ (⌈C / ε⌉₊ + 1)
  have hlo := (hD₁ d hodd (by omega)).1
  have hup := hC d (by omega)
  have hs := mul_inv_sq_le_of_ceil hC0 hε d (by omega)
  rw [abs_le]
  constructor <;> linarith

/-- **L4h1**, `λ₁,d → 6π` along odd `d`, from `OscLowerLimitsHyp` and `second_upper`. -/
theorem oscLam1_conv (h : OscLowerLimitsHyp) : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ,
    ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d → |oscLam1 d - 6 * π| ≤ ε := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := oscLam1_upper
  obtain ⟨D₁, hD₁⟩ := h ε hε
  refine ⟨max D₁ (max (⌈C / ε⌉₊ + 1) psiThreshold), fun d _ hodd hd => ?_⟩
  have hm1 := le_max_left D₁ (max (⌈C / ε⌉₊ + 1) psiThreshold)
  have hm2 := le_max_right D₁ (max (⌈C / ε⌉₊ + 1) psiThreshold)
  have hm3 := le_max_left (⌈C / ε⌉₊ + 1) psiThreshold
  have hm4 := le_max_right (⌈C / ε⌉₊ + 1) psiThreshold
  have hlo := (hD₁ d hodd (by omega)).2
  have hup := hC d (by omega)
  have hs := mul_inv_sq_le_of_ceil hC0 hε d (by omega)
  rw [abs_le]
  constructor <;> linarith

theorem oscLam0_tendsto (h : OscLowerLimitsHyp) :
    Filter.Tendsto (fun k : ℕ => oscLam0 (2 * k + 1)) Filter.atTop (nhds (2 * π)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := oscLam0_conv h (ε / 2) (by linarith)
  refine ⟨D, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have := hD (2 * k + 1) ⟨k, rfl⟩ (by omega)
  linarith

theorem oscLam1_tendsto (h : OscLowerLimitsHyp) :
    Filter.Tendsto (fun k : ℕ => oscLam1 (2 * k + 1)) Filter.atTop (nhds (6 * π)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := oscLam1_conv h (ε / 2) (by linarith)
  refine ⟨D, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have := hD (2 * k + 1) ⟨k, rfl⟩ (by omega)
  linarith

/-- **L4h1**, the gap: from `OscLowerLimitsHyp`, for large odd `d` every eigenvalue of `oscQR d` other than
the lowest is at least `λ₀,d + 2π` (the hypothesis `hgap` of `eigvec_approx` with `δ = 2π`). -/
theorem osc_gap_of_lower (h : OscLowerLimitsHyp) : ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d →
    ∀ i : Fin (d * d), i ≠ ⟨d * d - 1, by have := Nat.pos_of_ne_zero (NeZero.ne (d * d)); omega⟩ →
      oscLam0 d + 2 * π ≤ (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) i := by
  obtain ⟨C, hC0, hC⟩ := oscLam0_upper
  obtain ⟨D₁, hD₁⟩ := h π pi_pos
  refine ⟨max D₁ (⌈C / π⌉₊ + 1) + 2, fun d _ hodd hd i hi => ?_⟩
  have hm1 := le_max_left D₁ (⌈C / π⌉₊ + 1)
  have hm2 := le_max_right D₁ (⌈C / π⌉₊ + 1)
  have hd3 : 2 ≤ d := by omega
  have h2 : 2 ≤ d * d := by
    have := Nat.mul_le_mul hd3 hd3
    omega
  have hlo := (hD₁ d hodd (by omega)).2
  have hup := hC d (by omega)
  have hs := mul_inv_sq_le_of_ceil hC0 pi_pos d (by omega)
  have hsec : oscLam1 d ≤ (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) i :=
    second_le_eigenvalues (oscQR_isSymmetric d) (finrank_oscR d) h2 i hi
  linarith

end BLT

module

public import BLTAudit.Basic
public import BLTAudit.MinMaxSecond
public import BLTAudit.EigvecApprox
public import BLTAudit.OscillatorGapCond
public import BLTAudit.QuasimodeReal

@[expose] public section

/-!
# L5b2. The quasimode is close to the lowest eigenvector, under the lower limits

Let `b₀ = oscB0 d` be Mathlib's eigenvector of the real operator `oscQR d` (L4e1) at the index
`oscI0 d = ⟨d² − 1, _⟩` of the lowest eigenvalue `λ₀,d` (Mathlib sorts eigenvalues decreasingly), and
let `oscB0s d = ± b₀`, with the sign chosen so that `⟪± b₀, w_d⟫ ≥ 0`, where `w_d = quasiWR d` is the
normalized real quasimode of L5b1.

Proved here:
* `norm_oscB0`, `norm_oscB0s`: `‖b₀‖ = ‖± b₀‖ = 1`; `inner_oscB0s_nonneg`: `⟪± b₀, w_d⟫ ≥ 0`;
* `quasimode_approx` (L5b2): FROM the named hypothesis `OscLowerLimitsHyp` (L4h1), there are `C ≥ 0`
  and `D` with `‖w_d − (± b₀)‖ ≤ C h⁴` (`h = 1/d`) for every odd `d ≥ D`.

Route: `eigvec_approx` (L5a) with `Λ = Λ_d = 2π − π² h²/2`, `δ = 2π` and the residual bound of
`quasimode_real` (L5b1). The gap `Λ_d + 2π ≤ μ_i` for `i ≠ oscI0 d` holds because `Λ_d ≤ 2π`,
`μ_i ≥ λ₁,d` (`second_le_eigenvalues`, L4c) and `λ₁,d ≥ 6π − π` (the hypothesis with `ε = π`).
When `⟪b₀, w_d⟫ < 0`, `eigvec_approx` is applied to `−w_d`.

NOT proved here: the lower limits `OscLowerLimitsHyp` are ASSUMED (proving them is L4h2, which needs
the compactness step L4g). Nor is `± b₀` identified with the positive minimizer of D4c (L5b3).
Nothing here proves L5b, [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- The index of the lowest eigenvalue of `oscQR d`. -/
def oscI0 (d : ℕ) [NeZero (d * d)] : Fin (d * d) :=
  ⟨d * d - 1, by have := Nat.pos_of_ne_zero (NeZero.ne (d * d)); omega⟩

/-- Mathlib's unit eigenvector of `oscQR d` for the lowest eigenvalue. -/
def oscB0 (d : ℕ) [NeZero (d * d)] : EuclideanSpace ℝ (ZMod (d * d)) :=
  (oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d) (oscI0 d)

/-- `± b₀`, with the sign making its inner product with `w_d` nonnegative. -/
def oscB0s (d : ℕ) [NeZero (d * d)] : EuclideanSpace ℝ (ZMod (d * d)) :=
  if 0 ≤ inner ℝ (oscB0 d) (quasiWR d) then oscB0 d else -oscB0 d

theorem norm_oscB0 (d : ℕ) [NeZero (d * d)] : ‖oscB0 d‖ = 1 :=
  ((oscQR_isSymmetric d).eigenvectorBasis (finrank_oscR d)).orthonormal.1 (oscI0 d)

theorem norm_oscB0s (d : ℕ) [NeZero (d * d)] : ‖oscB0s d‖ = 1 := by
  by_cases hc : 0 ≤ inner ℝ (oscB0 d) (quasiWR d)
  · rw [oscB0s, if_pos hc]
    exact norm_oscB0 d
  · rw [oscB0s, if_neg hc, norm_neg]
    exact norm_oscB0 d

theorem inner_oscB0s_nonneg (d : ℕ) [NeZero (d * d)] : 0 ≤ inner ℝ (oscB0s d) (quasiWR d) := by
  by_cases hc : 0 ≤ inner ℝ (oscB0 d) (quasiWR d)
  · rw [oscB0s, if_pos hc]
    exact hc
  · rw [oscB0s, if_neg hc, inner_neg_left]
    linarith [not_le.mp hc]

/-- **L5b2**, from the named hypothesis `OscLowerLimitsHyp` (assumed, not proved): the normalized
quasimode `w_d` is within `C h⁴` of the lowest eigenvector `± b₀` of `oscQR d` for large odd `d`. -/
theorem quasimode_approx (h : OscLowerLimitsHyp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d →
      ‖quasiWR d - oscB0s d‖ ≤ C * (1 / (d : ℝ)) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := quasimode_real
  obtain ⟨D₁, hD₁⟩ := h π pi_pos
  refine ⟨2 * C / (2 * π), div_nonneg (by linarith) (by positivity), max D₁ 2,
    fun d _ hodd hd => ?_⟩
  have hm1 := le_max_left D₁ 2
  have hm2 := le_max_right D₁ 2
  have hd2 : 2 ≤ d := by omega
  have h2 : 2 ≤ d * d := by
    have := Nat.mul_le_mul hd2 hd2
    omega
  obtain ⟨hw, hres⟩ := hC d (by omega)
  have hlo := (hD₁ d hodd (by omega)).2
  have hgap : ∀ i, i ≠ oscI0 d → (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) + 2 * π ≤
      (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) i := by
    intro i hi
    have hsec : oscLam1 d ≤ (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) i :=
      second_le_eigenvalues (oscQR_isSymmetric d) (finrank_oscR d) h2 i hi
    have hp : 0 ≤ π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2 := by positivity
    linarith [pi_pos]
  have hδ : (0 : ℝ) < 2 * π := by positivity
  have hfin : 2 * (C * (1 / (d : ℝ)) ^ 4) / (2 * π) = 2 * C / (2 * π) * (1 / (d : ℝ)) ^ 4 := by
    ring
  rw [← hfin]
  by_cases hc : 0 ≤ inner ℝ (oscB0 d) (quasiWR d)
  · rw [oscB0s, if_pos hc]
    exact eigvec_approx (oscQR_isSymmetric d) (finrank_oscR d) (oscI0 d) hδ hgap hw hc hres
  · rw [oscB0s, if_neg hc, sub_neg_eq_add]
    have hlt : inner ℝ (oscB0 d) (quasiWR d) < 0 := not_le.mp hc
    have hw' : ‖-quasiWR d‖ = 1 := by
      rw [norm_neg]
      exact hw
    have hc' : 0 ≤ inner ℝ (oscB0 d) (-quasiWR d) := by
      rw [inner_neg_right]
      linarith
    have hres' : ‖oscQR d (-quasiWR d) - (2 * π - π ^ 2 * (1 / (d : ℝ)) ^ 2 / 2) • (-quasiWR d)‖ ≤
        C * (1 / (d : ℝ)) ^ 4 := by
      rw [map_neg, smul_neg, neg_sub_neg, norm_sub_rev]
      exact hres
    have key : ‖-quasiWR d - oscB0 d‖ ≤ 2 * (C * (1 / (d : ℝ)) ^ 4) / (2 * π) :=
      eigvec_approx (oscQR_isSymmetric d) (finrank_oscR d) (oscI0 d) hδ hgap hw' hc' hres'
    have e : -quasiWR d - oscB0 d = -(quasiWR d + oscB0 d) := by abel
    rw [e, norm_neg] at key
    exact key

end BLT

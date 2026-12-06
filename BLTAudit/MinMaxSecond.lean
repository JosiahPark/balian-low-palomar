module

public import BLTAudit.Basic

@[expose] public section

/-!
# L4c. The second eigenvalue: the easy half of min–max

Pure linear algebra, with no oscillator. Let `T` be a symmetric linear map on a finite-dimensional real inner product space
`E` with `finrank ℝ E = n`, and let `μ = hT.eigenvalues hn` and `b = hT.eigenvectorBasis hn` be Mathlib's eigenvalues and
orthonormal eigenvector basis (sorted in DECREASING order, so the lowest eigenvalue is `μ ⟨n − 1, _⟩` and the second lowest is
`μ ⟨n − 2, _⟩`). This file proves:

* `inner_self_apply_eq_sum`, `norm_sq_eq_sum`: `⟪x, T x⟫ = ∑_i μ_i ⟪b_i, x⟫²` and `‖x‖² = ∑_i ⟪b_i, x⟫²`;
* `mul_norm_sq_le_inner`: if `m ≤ μ_i` for all `i`, then `m ‖x‖² ≤ ⟪x, T x⟫`; and `lowest_mul_norm_sq_le` (`λ₀ ‖x‖² ≤ ⟪x, T x⟫`);
* `mul_norm_sq_le_inner_of_orth`: if `m ≤ μ_i` for `i ≠ i₀` and `⟪b_{i₀}, x⟫ = 0`, then `m ‖x‖² ≤ ⟪x, T x⟫`; and
  `second_mul_norm_sq_le_of_orth` (`λ₁ ‖x‖² ≤ ⟪x, T x⟫` for `x` orthogonal to the lowest eigenvector);
* `exists_comb_orth`: in the span of two linearly independent vectors `u, v` there is `x ≠ 0` orthogonal to a given `b`;
* `second_le_of_two`, the easy half of min–max: for linearly independent `u, v` there is `x = α u + β v ≠ 0` with
  `λ₁ ‖x‖² ≤ ⟪x, T x⟫`, so `λ₁ ≤ sup {⟪x, T x⟫ / ‖x‖² : x ∈ span {u, v}, x ≠ 0}`.

The two-dimensional subspace of the roadmap item appears as the span of two linearly independent vectors (linear independence
written out as `α • u + β • v = 0 → α = 0 ∧ β = 0`), and the supremum as the existence of one `x` in it. What this file does
NOT prove: anything about `Q_d`, its eigenvalues or their limits (L4e, L4h); nothing toward [HA], [HU], [HL], Theorem 4.1 or
Theorem 1.1.
-/

namespace BLT

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} {n : ℕ}

theorem inner_eigvec_apply (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (i : Fin n) (x : E) :
    inner ℝ (hT.eigenvectorBasis hn i) (T x) =
      hT.eigenvalues hn i * inner ℝ (hT.eigenvectorBasis hn i) x := by
  rw [← hT (hT.eigenvectorBasis hn i) x, hT.apply_eigenvectorBasis hn i, real_inner_smul_left]
  first
    | rfl
    | simp

/-- `⟪x, T x⟫ = ∑_i μ_i ⟪b_i, x⟫²`. -/
theorem inner_self_apply_eq_sum (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (x : E) :
    inner ℝ x (T x) = ∑ i, hT.eigenvalues hn i * inner ℝ (hT.eigenvectorBasis hn i) x ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner x (T x)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [inner_eigvec_apply hT hn i x, real_inner_comm (hT.eigenvectorBasis hn i) x]
  ring

/-- `‖x‖² = ∑_i ⟪b_i, x⟫²`. -/
theorem norm_sq_eq_sum (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ i, inner ℝ (hT.eigenvectorBasis hn i) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (hT.eigenvectorBasis hn).sum_inner_mul_inner x x]
  refine sum_congr rfl (fun i _ => ?_)
  rw [real_inner_comm (hT.eigenvectorBasis hn i) x]
  ring

/-- A lower bound for all eigenvalues bounds the Rayleigh quotient. -/
theorem mul_norm_sq_le_inner (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) {m : ℝ}
    (hm : ∀ i, m ≤ hT.eigenvalues hn i) (x : E) : m * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
  rw [inner_self_apply_eq_sum hT hn, norm_sq_eq_sum hT hn, mul_sum]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _))

/-- Orthogonal to `b_{i₀}`, a lower bound for the other eigenvalues bounds the Rayleigh quotient. -/
theorem mul_norm_sq_le_inner_of_orth (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (i₀ : Fin n)
    {m : ℝ} (hm : ∀ i, i ≠ i₀ → m ≤ hT.eigenvalues hn i) {x : E}
    (hx : inner ℝ (hT.eigenvectorBasis hn i₀) x = 0) : m * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
  rw [inner_self_apply_eq_sum hT hn, norm_sq_eq_sum hT hn, mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases h : i = i₀
  · rw [h, hx]
    simp
  · exact mul_le_mul_of_nonneg_right (hm i h) (sq_nonneg _)

/-- In the span of two linearly independent vectors there is a nonzero vector orthogonal to `b`. -/
theorem exists_comb_orth (b u v : E)
    (hli : ∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0) :
    ∃ x : E, x ≠ 0 ∧ (∃ α β : ℝ, x = α • u + β • v) ∧ inner ℝ b x = 0 := by
  by_cases h : inner ℝ b u = 0 ∧ inner ℝ b v = 0
  · refine ⟨u, ?_, ⟨1, 0, by simp⟩, h.1⟩
    intro hu
    have h10 := hli 1 0 (by simp [hu])
    exact one_ne_zero h10.1
  · refine ⟨inner ℝ b v • u + (-inner ℝ b u) • v, ?_, ⟨_, _, rfl⟩, ?_⟩
    · intro h0
      have hab := hli _ _ h0
      apply h
      constructor
      · have h2 := hab.2
        linarith
      · exact hab.1
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring

/-- The lowest eigenvalue `λ₀ = μ ⟨n − 1, _⟩` bounds every Rayleigh quotient from below. -/
theorem lowest_mul_norm_sq_le (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (h1 : 1 ≤ n)
    (x : E) : hT.eigenvalues hn ⟨n - 1, by omega⟩ * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
  refine mul_norm_sq_le_inner hT hn (fun i => ?_) x
  apply hT.eigenvalues_antitone hn
  rw [Fin.le_iff_val_le_val]
  have := i.isLt
  show i.val ≤ n - 1
  omega

theorem second_le_eigenvalues (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (h2 : 2 ≤ n) :
    ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ →
      hT.eigenvalues hn ⟨n - 2, by omega⟩ ≤ hT.eigenvalues hn i := by
  intro i hi
  apply hT.eigenvalues_antitone hn
  rw [Fin.le_iff_val_le_val]
  have hne : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
  have := i.isLt
  show i.val ≤ n - 2
  omega

/-- Orthogonal to the lowest eigenvector, `λ₁ = μ ⟨n − 2, _⟩` bounds the Rayleigh quotient from below. -/
theorem second_mul_norm_sq_le_of_orth (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n)
    (h2 : 2 ≤ n) {x : E} (hx : inner ℝ (hT.eigenvectorBasis hn ⟨n - 1, by omega⟩) x = 0) :
    hT.eigenvalues hn ⟨n - 2, by omega⟩ * ‖x‖ ^ 2 ≤ inner ℝ x (T x) :=
  mul_norm_sq_le_inner_of_orth hT hn _ (second_le_eigenvalues hT hn h2) hx

/-- **L4c**, the easy half of min–max: every two-dimensional span contains `x ≠ 0` with `λ₁ ‖x‖² ≤ ⟪x, T x⟫`. -/
theorem second_le_of_two (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (h2 : 2 ≤ n) (u v : E)
    (hli : ∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0) :
    ∃ x : E, x ≠ 0 ∧ (∃ α β : ℝ, x = α • u + β • v) ∧
      hT.eigenvalues hn ⟨n - 2, by omega⟩ * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
  obtain ⟨x, hx0, hxuv, hxb⟩ := exists_comb_orth (hT.eigenvectorBasis hn ⟨n - 1, by omega⟩) u v hli
  exact ⟨x, hx0, hxuv, second_mul_norm_sq_le_of_orth hT hn h2 hxb⟩

end BLT

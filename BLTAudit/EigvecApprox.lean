module

public import BLTAudit.Basic
public import BLTAudit.MinMaxSecond

@[expose] public section

/-!
# L5a. The abstract eigenvector step

Pure linear algebra, with no oscillator. Let `T` be a symmetric linear map on a finite-dimensional real inner product space
`E` with `finrank ℝ E = n`, with Mathlib's eigenvalues `μ_i = hT.eigenvalues hn i` and orthonormal eigenvector basis
`b_i = hT.eigenvectorBasis hn i` (as in L4c). This file proves:

* `inner_eigvec_eigvec`: `⟪b_i, b_j⟫ = if i = j then 1 else 0`;
* `norm_sq_sub_smul_eq_sum`: `‖T x − Λ x‖² = ∑_i (μ_i − Λ)² ⟪b_i, x⟫²`;
* `norm_sq_sub_eigvec_eq_sum`: `‖x − b_{i₀}‖² = ∑_i (⟪b_i, x⟫ − [i = i₀])²`;
* `off_sq_sum_le`: if `Λ + δ ≤ μ_i` for every `i ≠ i₀`, then `δ² ∑_{i ≠ i₀} ⟪b_i, x⟫² ≤ ‖T x − Λ x‖²`;
* `eigvec_approx` (L5a): if moreover `δ > 0`, `‖w‖ = 1`, `⟪b_{i₀}, w⟫ ≥ 0` and `‖T w − Λ w‖ ≤ ε`, then `‖w − b_{i₀}‖ ≤ 2 ε / δ`.

No assumption is made on `μ_{i₀}` itself: the gap is measured from `Λ`, as in the statement of L4h. What this file does NOT
prove: anything about `Q_d`, its ground vector or the bound of L5b; nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

namespace BLT

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} {n : ℕ}

/-- The eigenvector basis is orthonormal. -/
theorem inner_eigvec_eigvec (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (i j : Fin n) :
    inner ℝ (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal i j

/-- `‖T x − Λ x‖² = ∑_i (μ_i − Λ)² ⟪b_i, x⟫²`. -/
theorem norm_sq_sub_smul_eq_sum (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (Λ : ℝ) (x : E) :
    ‖T x - Λ • x‖ ^ 2 =
      ∑ i, (hT.eigenvalues hn i - Λ) ^ 2 * inner ℝ (hT.eigenvectorBasis hn i) x ^ 2 := by
  rw [norm_sq_eq_sum hT hn]
  refine sum_congr rfl (fun i _ => ?_)
  rw [inner_sub_right, inner_eigvec_apply hT hn i x, real_inner_smul_right]
  ring

/-- `‖x − b_{i₀}‖² = ∑_i (⟪b_i, x⟫ − [i = i₀])²`. -/
theorem norm_sq_sub_eigvec_eq_sum (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (i₀ : Fin n)
    (x : E) :
    ‖x - hT.eigenvectorBasis hn i₀‖ ^ 2 =
      ∑ i, (inner ℝ (hT.eigenvectorBasis hn i) x - if i = i₀ then 1 else 0) ^ 2 := by
  rw [norm_sq_eq_sum hT hn]
  refine sum_congr rfl (fun i _ => ?_)
  rw [inner_sub_right, inner_eigvec_eigvec hT hn i i₀]

/-- Off `i₀` the eigenvalues are at least `Λ + δ`, so the residual controls the components off `b_{i₀}`. -/
theorem off_sq_sum_le (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (i₀ : Fin n) {Λ δ : ℝ}
    (hδ : 0 ≤ δ) (hgap : ∀ i, i ≠ i₀ → Λ + δ ≤ hT.eigenvalues hn i) (x : E) :
    δ ^ 2 * ∑ i ∈ univ.erase i₀, inner ℝ (hT.eigenvectorBasis hn i) x ^ 2 ≤ ‖T x - Λ • x‖ ^ 2 := by
  rw [norm_sq_sub_smul_eq_sum hT hn, mul_sum]
  calc ∑ i ∈ univ.erase i₀, δ ^ 2 * inner ℝ (hT.eigenvectorBasis hn i) x ^ 2
      ≤ ∑ i ∈ univ.erase i₀, (hT.eigenvalues hn i - Λ) ^ 2 * inner ℝ (hT.eigenvectorBasis hn i) x ^ 2 := by
        refine sum_le_sum (fun i hi => ?_)
        have hne : i ≠ i₀ := ne_of_mem_erase hi
        have h1 : δ ≤ hT.eigenvalues hn i - Λ := by linarith [hgap i hne]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ h1 2) (sq_nonneg _)
    _ ≤ ∑ i, (hT.eigenvalues hn i - Λ) ^ 2 * inner ℝ (hT.eigenvectorBasis hn i) x ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => by positivity)

/-- **L5a.** A unit `w` with a small residual `‖T w − Λ w‖ ≤ ε`, where the eigenvalues off `i₀` are at least `Λ + δ`, is
within `2 ε / δ` of `b_{i₀}` once `⟪b_{i₀}, w⟫ ≥ 0`. -/
theorem eigvec_approx (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) (i₀ : Fin n)
    {Λ δ ε : ℝ} (hδ : 0 < δ) (hgap : ∀ i, i ≠ i₀ → Λ + δ ≤ hT.eigenvalues hn i)
    {w : E} (hw : ‖w‖ = 1) (hc : 0 ≤ inner ℝ (hT.eigenvectorBasis hn i₀) w)
    (hε : ‖T w - Λ • w‖ ≤ ε) :
    ‖w - hT.eigenvectorBasis hn i₀‖ ≤ 2 * ε / δ := by
  have hi₀ : i₀ ∈ (univ : Finset (Fin n)) := mem_univ _
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  -- `1 = c² + s`
  have h1 : (1 : ℝ) = inner ℝ (hT.eigenvectorBasis hn i₀) w ^ 2 +
      ∑ i ∈ univ.erase i₀, inner ℝ (hT.eigenvectorBasis hn i) w ^ 2 := by
    have h := norm_sq_eq_sum hT hn w
    rw [hw, one_pow,
      ← add_sum_erase univ (fun i => inner ℝ (hT.eigenvectorBasis hn i) w ^ 2) hi₀] at h
    exact h
  -- `‖w − b_{i₀}‖² = (c − 1)² + s`
  have h2 : ‖w - hT.eigenvectorBasis hn i₀‖ ^ 2 = (inner ℝ (hT.eigenvectorBasis hn i₀) w - 1) ^ 2 +
      ∑ i ∈ univ.erase i₀, inner ℝ (hT.eigenvectorBasis hn i) w ^ 2 := by
    rw [norm_sq_sub_eigvec_eq_sum hT hn i₀,
      ← add_sum_erase univ
        (fun i => (inner ℝ (hT.eigenvectorBasis hn i) w - if i = i₀ then 1 else 0) ^ 2) hi₀]
    rw [if_pos rfl]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    rw [if_neg (ne_of_mem_erase hi), sub_zero]
  -- `δ² s ≤ ε²`
  have h3 := off_sq_sum_le hT hn i₀ hδ.le hgap w
  have h4 : ‖T w - Λ • w‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hε 2
  have hs0 : 0 ≤ ∑ i ∈ univ.erase i₀, inner ℝ (hT.eigenvectorBasis hn i) w ^ 2 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  have hsle : ∑ i ∈ univ.erase i₀, inner ℝ (hT.eigenvectorBasis hn i) w ^ 2 ≤ ε ^ 2 / δ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hδ 2)]
    linarith
  -- `(c − 1)² ≤ s` since `0 ≤ c ≤ 1`
  have hc1 : inner ℝ (hT.eigenvectorBasis hn i₀) w ≤ 1 := by nlinarith
  have hcs : (inner ℝ (hT.eigenvectorBasis hn i₀) w - 1) ^ 2 ≤
      ∑ i ∈ univ.erase i₀, inner ℝ (hT.eigenvectorBasis hn i) w ^ 2 := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hc1)]
  have hfin : ‖w - hT.eigenvectorBasis hn i₀‖ ^ 2 ≤ (2 * ε / δ) ^ 2 := by
    have e : (2 * ε / δ) ^ 2 = 4 * (ε ^ 2 / δ ^ 2) := by ring
    have hq : 0 ≤ ε ^ 2 / δ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [e, h2]
    linarith
  have hB : 0 ≤ 2 * ε / δ := div_nonneg (by linarith) hδ.le
  first
    | exact le_of_pow_le_pow_left₀ two_ne_zero hB hfin
    | exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).mp hfin
    | nlinarith [norm_nonneg (w - hT.eigenvectorBasis hn i₀)]

end BLT

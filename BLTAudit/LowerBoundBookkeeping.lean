module

public import BLTAudit.Basic

@[expose] public section

/-!
# I5. Three arithmetic steps of §4.2–§4.3 for [HL]

Paper §4.2–§4.3, the bookkeeping around the ball-growth argument for the lower bound. Proved here, as
statements about integers and real numbers only (no array `ζ`, no Zak energy, no grid):

* `int_le_sq`, `one_le_sum_sq_of_sum_eq_one` ((L15)): integers `Q i` with `∑ i ∈ s, Q i = 1` have
  `1 ≤ ∑ i ∈ s, Q i ^ 2`, since `Q ≤ Q ^ 2` for an integer `Q`;
* `gauge_link_le` ((L7)): for real `r r₀ R` and `0 < d` with `|r − r₀| ≤ R + 2`,
  `|2π (r − r₀) / d ^ 2| ≤ 2π (R + 2) / d ^ 2`;
* `gauge_error_le` ((L11)): for real `d ≥ 3`, `η = 1 / log d`, `R_d = d / √(log d)` and
  `δ = 2π (R_d + 2) / d ^ 2` (given as variables with their defining equations),
  `η⁻¹ * d ^ 2 * δ ^ 2 ≤ 36 π ^ 2`, because `η⁻¹ d² δ² = 4π² (1 + 2 √(log d) / d) ^ 2` and
  `√(log d) ≤ d` (`log d ≤ d − 1 ≤ d ^ 2`).

What this file does NOT prove: that the plaquette integers are the `Q i` of (L15), that the gauge links
of (L7) are the links of an actual array, the degree lemma (L12) on the twisted torus, the ball growth
(L14)–(L16), or (L19). So it proves nothing about [HL] itself, Theorem 4.1 or Theorem 1.1: H3 and H14
keep these as named hypotheses.
-/

noncomputable section

namespace BLT

/-- For an integer `q`, `q ≤ q ^ 2`. -/
theorem int_le_sq (q : ℤ) : q ≤ q ^ 2 := by
  by_cases h : q ≤ 0
  · nlinarith [sq_nonneg q]
  · have hq : 0 < q := by omega
    have h1 : 0 ≤ q * (q - 1) := mul_nonneg hq.le (by omega)
    nlinarith [h1]

/-- (L15): integers with sum `1` have sum of squares at least `1`. -/
theorem one_le_sum_sq_of_sum_eq_one {ι : Type*} (s : Finset ι) (Q : ι → ℤ)
    (h : ∑ i ∈ s, Q i = 1) : 1 ≤ ∑ i ∈ s, Q i ^ 2 := by
  have h1 : ∑ i ∈ s, Q i ≤ ∑ i ∈ s, Q i ^ 2 :=
    Finset.sum_le_sum fun i _ => int_le_sq (Q i)
  linarith

/-- (L7): the gauge link `2π (r − r₀) / d²` over a displacement of at most `R + 2`. -/
theorem gauge_link_le {r r₀ R d : ℝ} (hd : 0 < d) (h : |r - r₀| ≤ R + 2) :
    |2 * Real.pi * (r - r₀) / d ^ 2| ≤ 2 * Real.pi * (R + 2) / d ^ 2 := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_div, abs_of_pos hd2, abs_mul, abs_of_pos hpi]
  first
    | exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hpi.le) hd2.le
    | exact (div_le_div_iff_of_pos_right hd2).mpr (mul_le_mul_of_nonneg_left h hpi.le)
    | gcongr

/-- (L11): with `η = 1 / log d`, `R_d = d / √(log d)` and `δ = 2π (R_d + 2) / d²`, for `d ≥ 3`,
`η⁻¹ d² δ² ≤ 36 π²`. -/
theorem gauge_error_le {d η Rd δ : ℝ} (hd : 3 ≤ d) (hη : η = 1 / Real.log d)
    (hR : Rd = d / Real.sqrt (Real.log d)) (hδ : δ = 2 * Real.pi * (Rd + 2) / d ^ 2) :
    η⁻¹ * d ^ 2 * δ ^ 2 ≤ 36 * Real.pi ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hdne : d ≠ 0 := hd0.ne'
  have hL : 0 < Real.log d := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (Real.log d) := Real.sqrt_pos.mpr hL
  have hs2 : Real.sqrt (Real.log d) ^ 2 = Real.log d := Real.sq_sqrt hL.le
  have hsd : Real.sqrt (Real.log d) ≤ d := by
    rw [Real.sqrt_le_iff]
    refine ⟨hd0.le, ?_⟩
    have h1 := Real.log_le_sub_one_of_pos hd0
    have h2 : 0 ≤ d * (d - 1) := mul_nonneg hd0.le (by linarith)
    nlinarith [h1, h2]
  set s := Real.sqrt (Real.log d) with hsdef
  have hsne : s ≠ 0 := hs.ne'
  have hηinv : η⁻¹ = s ^ 2 := by
    rw [hη, one_div, inv_inv, hs2]
  have key : η⁻¹ * d ^ 2 * δ ^ 2 = 4 * Real.pi ^ 2 * (1 + 2 * s / d) ^ 2 := by
    rw [hηinv, hδ, hR]
    first
      | (field_simp; ring)
      | field_simp
  rw [key]
  have h3 : 1 + 2 * s / d ≤ 3 := by
    have h4 : 2 * s / d ≤ 2 := by
      rw [div_le_iff₀ hd0]
      linarith
    linarith
  have h0 : 0 ≤ 1 + 2 * s / d := by positivity
  have hsq : (1 + 2 * s / d) ^ 2 ≤ 9 := by
    nlinarith [mul_le_mul h3 h3 h0 (by norm_num : (0 : ℝ) ≤ 3)]
  have h5 : 4 * Real.pi ^ 2 * (1 + 2 * s / d) ^ 2 ≤ 4 * Real.pi ^ 2 * 9 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

end BLT

end

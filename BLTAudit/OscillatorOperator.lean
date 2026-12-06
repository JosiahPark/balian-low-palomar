module

public import BLTAudit.GStandardForm

@[expose] public section

/-!
# L3a. The discrete oscillator `Q_d` and the relation (A6)

Notation of Appendix A.1 of the paper: `h = 1/d`, `N = d²`, nodes `x_j = j h`, and
`V_d (x) = 4 h⁻² sin² (π h x)`. On `ZMod (d * d) → ℂ` we set

  `oscQ d b = (d : ℂ)² • gStd b`,

i.e. `Q_d = h⁻² G_N` with `G_N` in standard coordinates (`gStd` of `BLTAudit/Basic.lean`). Proved here:

* `cos_two_pi_val_div_sq`: `cos (2π j / d²) = 1 − 2 sin² (π j / d²)`;
* `oscQ_apply`: the pointwise form
  `oscQ d b j = d² (2 b j − b (j − 1) − b (j + 1)) + 4 d² sin² (π j.val / d²) b j`, which is
  `h⁻² (2 b_j − b_{j−1} − b_{j+1}) + V_d (x_j) b_j` with `x_j = j.val / d`
  (from `4 − 2 cos 2t = 2 + 4 sin² t`);
* `ip_oscQ`: `⟨c, Q_d b⟩ = d² ⟨c, G_N b⟩`;
* `re_ip_oscQ`: `Re ⟨b, Q_d b⟩ = d² · energy b` (via `energy_eq_re_ip_gStd` of A6), and
  `im_ip_oscQ`: `Im ⟨b, Q_d b⟩ = 0`;
* `re_ip_oscQ_eq_sum`: `Re ⟨b, Q_d b⟩ = ∑_j (d² |b_j − b_{j+1}|² + 4 d² sin² (π j.val / d²) |b_j|²)`,
  which is `h⁻¹` times the quadratic form `h ∑_j (h⁻² |b_{j+1} − b_j|² + V_d (x_j) |b_j|²)` of A.1
  (via `sum_norm_sq_diffOp_dftU` of A6).

What this file does NOT prove: anything about the spectrum of `Q_d` (L4), the residual bound
(A5)–(A6) for the periodized quasimode (L3b–L3e), the sampled norm `‖·‖_d`, or any approximation of
the continuum operator `H₀`. It proves nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1
of the paper.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace BLT

/-- The discrete oscillator `Q_d = h⁻² G_N` of Appendix A.1 on `ℂ^{d²}`, `h = 1/d`. -/
def oscQ (d : ℕ) [NeZero (d * d)] (b : ZMod (d * d) → ℂ) : ZMod (d * d) → ℂ :=
  ((d : ℂ) ^ 2) • gStd b

variable {d : ℕ} [NeZero (d * d)]

/-- `cos (2π j / d²) = 1 − 2 sin² (π j / d²)`, with the denominator written as in `gStd`. -/
theorem cos_two_pi_val_div_sq (j : ZMod (d * d)) :
    Real.cos (2 * Real.pi * (j.val : ℝ) / ((d * d : ℕ) : ℝ)) =
      1 - 2 * Real.sin (Real.pi * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 := by
  have h2 : 2 * Real.pi * (j.val : ℝ) / ((d * d : ℕ) : ℝ) =
      2 * (Real.pi * (j.val : ℝ) / (d : ℝ) ^ 2) := by
    push_cast
    ring
  rw [h2, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * (j.val : ℝ) / (d : ℝ) ^ 2)]

/-- **L3a.** The pointwise form of `Q_d`:
`(Q_d b)_j = h⁻² (2 b_j − b_{j−1} − b_{j+1}) + V_d (x_j) b_j`, `V_d (x_j) = 4 d² sin² (π j / d²)`. -/
theorem oscQ_apply (b : ZMod (d * d) → ℂ) (j : ZMod (d * d)) :
    oscQ d b j = (d : ℂ) ^ 2 * (2 * b j - b (j - 1) - b (j + 1)) +
      ((4 * (d : ℝ) ^ 2 * Real.sin (Real.pi * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 : ℝ) : ℂ) * b j := by
  simp only [oscQ, gStd, Pi.smul_apply, smul_eq_mul]
  rw [cos_two_pi_val_div_sq j]
  generalize Real.sin (Real.pi * (j.val : ℝ) / (d : ℝ) ^ 2) = s
  push_cast
  ring

/-- `⟨c, Q_d b⟩ = d² ⟨c, G_N b⟩`. -/
theorem ip_oscQ (c b : ZMod (d * d) → ℂ) :
    ip c (oscQ d b) = (((d : ℝ) ^ 2 : ℝ) : ℂ) * ip c (gStd b) := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [oscQ, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **L3a.** The quadratic form of `Q_d`: `Re ⟨b, Q_d b⟩ = d² · energy b`. -/
theorem re_ip_oscQ (b : ZMod (d * d) → ℂ) :
    (ip b (oscQ d b)).re = (d : ℝ) ^ 2 * energy b := by
  rw [ip_oscQ, Complex.re_ofReal_mul, energy_eq_re_ip_gStd]

/-- `⟨b, Q_d b⟩` is real. -/
theorem im_ip_oscQ (b : ZMod (d * d) → ℂ) : (ip b (oscQ d b)).im = 0 := by
  rw [ip_oscQ, Complex.im_ofReal_mul, im_ip_gStd, mul_zero]

/-- **L3a.** The form of A.1, up to the factor `h`:
`Re ⟨b, Q_d b⟩ = ∑_j (h⁻² |b_j − b_{j+1}|² + V_d (x_j) |b_j|²)`. -/
theorem re_ip_oscQ_eq_sum (b : ZMod (d * d) → ℂ) :
    (ip b (oscQ d b)).re = ∑ j : ZMod (d * d),
      ((d : ℝ) ^ 2 * ‖b j - b (j + 1)‖ ^ 2 +
        4 * (d : ℝ) ^ 2 * Real.sin (Real.pi * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 * ‖b j‖ ^ 2) := by
  rw [re_ip_oscQ]
  unfold energy
  rw [sum_norm_sq_diffOp_dftU, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diffOp_apply, cos_two_pi_val_div_sq j]
  ring

end BLT

end

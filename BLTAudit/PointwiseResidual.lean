module

public import BLTAudit.Basic
public import BLTAudit.OscillatorGaussian
public import BLTAudit.OscillatorQuasimode
public import BLTAudit.PolyGaussChain
public import BLTAudit.PolyGaussBound
public import BLTAudit.GaussSecondDifference
public import BLTAudit.GaussPotential

@[expose] public section

/-!
# L3e3c. The pointwise residual of the corrected Gaussian

With `φ = oscPhi` (D1), `ψ = quasiPsi` (L2c), `u = φ + h² ψ` (`quasiU h`), `V h y = 4 / h² · sin² (π h y)` and
`Λ = 2π − π² h²/2`, the residual of Appendix A is

  `R h y = −(u (y + h) + u (y − h) − 2 u y) / h² + (V h y − Λ) u y`   (`residualR`).

This file proves `pointwise_residual`: there is `C ≥ 0` with `|R h y| ≤ C h⁴ e^{−y²}` for `0 < h ≤ 1` and all `y`.

Route: `residualR_eq` writes `R` exactly as
`−a − h² b + c + h² e + h⁴ (π²/2) ψ`, where `a`, `b` are the errors of the second differences of `φ` (to order `h⁴`) and
`ψ` (to order `h²`), and `c`, `e` the errors of the potential against `φ` (order `h⁴`) and `ψ` (order `h²`). The terms of
order `h⁰` and `h²` cancel by `oscPhi_eigen` (D1) and `quasimode_identity` (L2c), through `linear_combination`. Then
`gauss_second_difference` and its coarse form (L3e3a, for `P = 1` and `P = qPoly`), `gauss_potential` (L3e3b) and
`polyPhi_abs_le` (L3e2), with the identifications of L3e1 (`polyPhi_one`, `polyPhi_chain_one_two`, `polyPhi_chain_one_four`,
`polyPhi_qPoly`, `polyPhi_chain_qPoly_two`). The item writes `−h⁻² (…)`; here it is `−(…) / h²`, the same number.

What this file does NOT prove: anything about the finite operator `Q_d` or the periodization, or the residual bound
(L3e6); nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- The corrected Gaussian `u = φ + h² ψ`. -/
def quasiU (h y : ℝ) : ℝ := oscPhi y + h ^ 2 * quasiPsi y

/-- The pointwise residual `R h y = −(u (y + h) + u (y − h) − 2 u y) / h² + (V h y − Λ) u y`. -/
def residualR (h y : ℝ) : ℝ :=
  -((quasiU h (y + h) + quasiU h (y - h) - 2 * quasiU h y) / h ^ 2) +
    (4 / h ^ 2 * Real.sin (π * h * y) ^ 2 - (2 * π - π ^ 2 * h ^ 2 / 2)) * quasiU h y

/-- The residual in terms of the four expansion errors; orders `h⁰` and `h²` cancel. -/
theorem residualR_eq (h y : ℝ) :
    residualR h y =
      -((oscPhi (y + h) + oscPhi (y - h) - 2 * oscPhi y) / h ^ 2 - oscPhiDD y - h ^ 2 * oscPhiD4 y / 12)
      - h ^ 2 * ((quasiPsi (y + h) + quasiPsi (y - h) - 2 * quasiPsi y) / h ^ 2 - quasiPsiDD y)
      + (4 / h ^ 2 * Real.sin (π * h * y) ^ 2
          - (4 * π ^ 2 * y ^ 2 - 4 * π ^ 4 / 3 * h ^ 2 * y ^ 4)) * oscPhi y
      + h ^ 2 * ((4 / h ^ 2 * Real.sin (π * h * y) ^ 2 - 4 * π ^ 2 * y ^ 2) * quasiPsi y)
      + h ^ 4 * (π ^ 2 / 2) * quasiPsi y := by
  unfold residualR quasiU
  linear_combination (oscPhi_eigen y) + h ^ 2 * (quasimode_identity y)

/-- **L3e3c.** `|R h y| ≤ C h⁴ e^{−y²}` for `0 < h ≤ 1`. -/
theorem pointwise_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h y : ℝ, 0 < h → h ≤ 1 →
      |residualR h y| ≤ C * h ^ 4 * Real.exp (-y ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := gauss_second_difference 1
  obtain ⟨C₂, hC₂0, hC₂⟩ := gauss_second_difference_coarse qPoly
  obtain ⟨C₃, hC₃0, hC₃⟩ := gauss_potential 1
  obtain ⟨C₄, hC₄0, hC₄⟩ := gauss_potential qPoly
  obtain ⟨C₅, hC₅0, hC₅⟩ := polyPhi_abs_le qPoly
  have hk : 0 ≤ π ^ 2 / 2 := by positivity
  refine ⟨C₁ + C₂ + C₃ + C₄ + π ^ 2 / 2 * C₅,
    add_nonneg (add_nonneg (add_nonneg (add_nonneg hC₁0 hC₂0) hC₃0) hC₄0) (mul_nonneg hk hC₅0),
    fun h y hh hh1 => ?_⟩
  have hE : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hh4 : 0 ≤ h ^ 4 := by positivity
  -- the five bounds, rewritten to `φ` and `ψ`
  have t1 := hC₁ h y hh hh1
  rw [polyPhi_one, polyPhi_chain_one_two, polyPhi_chain_one_four] at t1
  have t2' := hC₂ h y hh hh1
  rw [polyPhi_qPoly, polyPhi_chain_qPoly_two] at t2'
  have t3 := (hC₃ h y hh hh1).1
  rw [polyPhi_one] at t3
  have t4' := (hC₄ h y hh hh1).2
  rw [polyPhi_qPoly] at t4'
  have t5' := hC₅ y
  rw [polyPhi_qPoly] at t5'
  have t2 : |h ^ 2 * ((quasiPsi (y + h) + quasiPsi (y - h) - 2 * quasiPsi y) / h ^ 2 - quasiPsiDD y)|
      ≤ C₂ * h ^ 4 * Real.exp (-y ^ 2) := by
    rw [abs_mul, abs_of_nonneg hh2]
    calc _ ≤ h ^ 2 * (C₂ * h ^ 2 * Real.exp (-y ^ 2)) := mul_le_mul_of_nonneg_left t2' hh2
      _ = C₂ * h ^ 4 * Real.exp (-y ^ 2) := by ring
  have t4 : |h ^ 2 * ((4 / h ^ 2 * Real.sin (π * h * y) ^ 2 - 4 * π ^ 2 * y ^ 2) * quasiPsi y)|
      ≤ C₄ * h ^ 4 * Real.exp (-y ^ 2) := by
    rw [abs_mul, abs_of_nonneg hh2]
    calc _ ≤ h ^ 2 * (C₄ * h ^ 2 * Real.exp (-y ^ 2)) := mul_le_mul_of_nonneg_left t4' hh2
      _ = C₄ * h ^ 4 * Real.exp (-y ^ 2) := by ring
  have t5 : |h ^ 4 * (π ^ 2 / 2) * quasiPsi y| ≤ π ^ 2 / 2 * C₅ * h ^ 4 * Real.exp (-y ^ 2) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hh4 hk)]
    calc _ ≤ h ^ 4 * (π ^ 2 / 2) * (C₅ * Real.exp (-y ^ 2)) :=
          mul_le_mul_of_nonneg_left t5' (mul_nonneg hh4 hk)
      _ = π ^ 2 / 2 * C₅ * h ^ 4 * Real.exp (-y ^ 2) := by ring
  obtain ⟨a1, a2⟩ := abs_le.mp t1
  obtain ⟨b1, b2⟩ := abs_le.mp t2
  obtain ⟨c1, c2⟩ := abs_le.mp t3
  obtain ⟨e1, e2⟩ := abs_le.mp t4
  obtain ⟨f1, f2⟩ := abs_le.mp t5
  rw [residualR_eq, abs_le]
  constructor <;> linarith

end BLT

end

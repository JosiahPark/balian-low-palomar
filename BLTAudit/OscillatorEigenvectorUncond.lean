module

public import BLTAudit.OscillatorEigenvector
public import BLTAudit.OscillatorLowerLimits

@[expose] public section

/-!
# L5b4. The ground vector of `Q_d`, with no named hypothesis

L5b2 (`quasimode_approx`, `BLTAudit/QuasimodeApprox.lean`) and L5b3 (`ground_approx`,
`BLTAudit/OscillatorEigenvector.lean`) were proved from the named hypothesis `OscLowerLimitsHyp`
(L4h1). That hypothesis is now a theorem, `osc_lower_limits` (L4h2), so both hold unconditionally.

Proved here, with no named hypothesis (`h = 1/d`, `w_d = quasiWR d` the normalized real quasimode of
L5b1, `oscB0s d = ± b₀` the lowest unit eigenvector of `oscQR d` with the sign of L5b2):
* `quasimode_approx_uncond` (L5b2 unconditionally): there are `C ≥ 0` and `D` with
  `‖w_d − ± b₀‖ ≤ C h⁴` for every odd `d ≥ D`;
* `ground_approx_uncond` (L5b3 unconditionally, the statement of L5b): there are `C ≥ 0` and `D` such
  that for every odd `d ≥ D` and every positive minimizer `w` of `ground_state` (D4c), `± b₀ = w`,
  `‖w_d − w‖ ≤ C h⁴`, and `‖√d · w − √d · w_d‖_d ≤ C h⁴` for the `‖·‖_d`-unit vectors.

Not proved here: the uniform Zak approximation [HA] (L6d) and the discharge of the finite-Hermite
hypotheses (L7); nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

namespace BLT

/-- **L5b4**, L5b2 with no named hypothesis: `‖w_d − ± b₀‖ ≤ C h⁴` for every odd `d ≥ D`. -/
theorem quasimode_approx_uncond :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d →
      ‖quasiWR d - oscB0s d‖ ≤ C * (1 / (d : ℝ)) ^ 4 :=
  quasimode_approx osc_lower_limits

/-- **L5b4**, the statement of L5b with no named hypothesis: for every odd `d ≥ D` and every positive
minimizer `w` (D4c), `± b₀ = w`, `‖w_d − w‖ ≤ C h⁴` and `‖√d · w − √d · w_d‖_d ≤ C h⁴`. -/
theorem ground_approx_uncond :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d →
      ∀ w : ZMod (d * d) → ℝ, IsGround w → (∀ j, 0 < w j) →
        oscB0s d = WithLp.toLp 2 w ∧
        ‖quasiWR d - WithLp.toLp 2 w‖ ≤ C * (1 / (d : ℝ)) ^ 4 ∧
        sampledNorm d (fun j => ((Real.sqrt (d : ℝ) * (w j - quasiWR d j) : ℝ) : ℂ)) ≤
          C * (1 / (d : ℝ)) ^ 4 :=
  ground_approx osc_lower_limits

end BLT

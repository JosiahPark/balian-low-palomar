module

public import BLTAudit.OscillatorTransfer

@[expose] public section

/-!
# L4h2. The lower limits of the first two eigenvalues of `Q_d`

With `μ` Mathlib's eigenvalues of the real operator `oscQR d` (L4e1), sorted decreasingly,
`λ₀,d = oscLam0 d = μ ⟨d² − 1, _⟩` and `λ₁,d = oscLam1 d = μ ⟨d² − 2, _⟩` (L4h1).

Proved here: `osc_lower_limits : OscLowerLimitsHyp`, i.e. for every `ε > 0`, for all large odd `d`,
`λ₀,d ≥ 2π − ε` and `λ₁,d ≥ 6π − ε`, with no named hypothesis left. It is
`osc_lower_limits_of_transfer` (L4h2e, `BLTAudit/OscillatorLowerFromTransfer.lean`) applied to
`oscTransferHyp` (L4h2d, `BLTAudit/OscillatorTransfer.lean`): grid vectors are carried linearly, by
quadratic B-spline sums of a cut-off, into the real `C¹` compactly supported test class of L4f4, where
the continuum bounds `2π` and `6π` hold. The route is the `C¹` transfer, not the compactness and lower
semicontinuity step L4g3.

Not proved here: the compactness step L4g3 (still open as a statement of its own, and not used); the
gap itself is stated in `BLTAudit/OscillatorGap.lean` (L4h3); nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

namespace BLT

/-- **L4h2**, the lower limits, now proved with no named hypothesis: for every `ε > 0` there is `D`
with `λ₀,d ≥ 2π − ε` and `λ₁,d ≥ 6π − ε` for every odd `d ≥ D`. The proof is the `C¹` transfer of grid
vectors to the test class of L4f4 (`oscTransferHyp` with `osc_lower_limits_of_transfer`), not the
compactness step L4g3. -/
theorem osc_lower_limits : OscLowerLimitsHyp :=
  osc_lower_limits_of_transfer oscTransferHyp

end BLT

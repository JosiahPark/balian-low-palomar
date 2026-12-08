module

public import BLTAudit.OscillatorLowerLimits

@[expose] public section

/-!
# L4h3. The gap (A4) of `Q_d`, the statement of L4

With `μ` Mathlib's eigenvalues of the real operator `oscQR d` (L4e1), sorted decreasingly,
`λ₀,d = oscLam0 d = μ ⟨d² − 1, _⟩` and `λ₁,d = oscLam1 d = μ ⟨d² − 2, _⟩` (L4h1).

Proved here, with no named hypothesis: the conclusions of L4h1 (`BLTAudit/OscillatorGapCond.lean`) with
`OscLowerLimitsHyp` discharged by `osc_lower_limits` (L4h2):
* `osc_lam0_conv`, `osc_lam1_conv`: `|λ₀,d − 2π| ≤ ε` and `|λ₁,d − 6π| ≤ ε` for all large odd `d`;
* `osc_lam0_tendsto`, `osc_lam1_tendsto`: `λ₀,d → 2π` and `λ₁,d → 6π` along `d = 2k + 1`;
* `osc_gap`: the gap (A4) of L4: for large odd `d`, every eigenvalue of `oscQR d` other than the
  lowest is at least `λ₀,d + 2π` (the hypothesis `hgap` of `eigvec_approx`, L5a, with `δ = 2π`).

Not proved here: the ground-vector estimate of L5b, which uses this gap; nothing toward [HA], [HU],
[HL], Theorem 4.1 or Theorem 1.1.
-/

namespace BLT

open Real

/-- **L4h3**, `λ₀,d → 2π` along odd `d`, with no named hypothesis. -/
theorem osc_lam0_conv : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ,
    ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d → |oscLam0 d - 2 * π| ≤ ε :=
  oscLam0_conv osc_lower_limits

/-- **L4h3**, `λ₁,d → 6π` along odd `d`, with no named hypothesis. -/
theorem osc_lam1_conv : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ,
    ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d → |oscLam1 d - 6 * π| ≤ ε :=
  oscLam1_conv osc_lower_limits

/-- **L4h3**, `λ₀,2k+1 → 2π`. -/
theorem osc_lam0_tendsto :
    Filter.Tendsto (fun k : ℕ => oscLam0 (2 * k + 1)) Filter.atTop (nhds (2 * π)) :=
  oscLam0_tendsto osc_lower_limits

/-- **L4h3**, `λ₁,2k+1 → 6π`. -/
theorem osc_lam1_tendsto :
    Filter.Tendsto (fun k : ℕ => oscLam1 (2 * k + 1)) Filter.atTop (nhds (6 * π)) :=
  oscLam1_tendsto osc_lower_limits

/-- **L4h3**, the gap (A4) of L4, with no named hypothesis: for large odd `d`, every eigenvalue of
`oscQR d` other than the lowest is at least `λ₀,d + 2π`; together with `osc_lam0_tendsto` and
`osc_lam1_tendsto` (`λ₀,d → 2π`, `λ₁,d → 6π`). -/
theorem osc_gap : ∃ D : ℕ, ∀ (d : ℕ) [NeZero (d * d)], Odd d → D ≤ d →
    ∀ i : Fin (d * d), i ≠ ⟨d * d - 1, by have := Nat.pos_of_ne_zero (NeZero.ne (d * d)); omega⟩ →
      oscLam0 d + 2 * π ≤ (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) i :=
  osc_gap_of_lower osc_lower_limits

end BLT

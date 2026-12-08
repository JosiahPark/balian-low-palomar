module

public import BLTAudit.BadPlaquettes

@[expose] public section

/-!
# M2. The initial radii: `S₀ = 10 #bad ≤ C₂ (log d)³` (§4.3, (L14); roadmap section M, [HLζ])

The ball growth of §4.3 starts from balls of radius `10` around the bad plaquettes at
`η = 1 / log d`, so the initial radius sum is `S₀ = 10 #bad`. This file proves (L14) for the bad
plaquettes of M1 (`badPlaquettes` of `BLTAudit/BadPlaquettes.lean`):

* `ten_mul_card_bad_le`: for a twisted array, a natural `d ≥ 2` and `zakEnergy d ζ ≤ C₀ log d`,
  `10 #badPlaquettes d ζ (1 / log d) ≤ 5 π² C₀ (log d)³`.

It combines `card_badPlaquettes_le` of M1 (`#bad ≤ 2 (#largeEdgesR + #largeEdgesQ)`, the second
inequality of (L5)) with `four_mul_card_large_edges_le` of G2
(`4 (#largeEdgesR + #largeEdgesQ) ≤ π² C₀ (log d)³`, the middle inequality of (L5)). The constant
is `C₂ = 5 π² C₀`, and the inequality has the form of the hypothesis `hS` of
`lower_bound_arithmetic` (E5).

Not proved here: the hypothesis `zakEnergy d ζ ≤ C₀ log d` (an assumption of Theorem 4.1); the
ball growth of §4.3 itself, the test function and the duality argument of section M. It proves
nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

open Finset

namespace BLT

/-- Cast of `a ≤ 2 b` from `ℕ` to `ℝ`. -/
theorem initRad_cast_le_two_mul {a b : ℕ} (h : a ≤ 2 * b) : (a : ℝ) ≤ 2 * (b : ℝ) := by
  first
    | exact_mod_cast h
    | (have hc : (a : ℝ) ≤ ((2 * b : ℕ) : ℝ) := Nat.cast_le.mpr h
       rw [Nat.cast_mul, Nat.cast_ofNat] at hc
       exact hc)

/-- (L14): `S₀ = 10 #bad ≤ (5π² C₀) (log d)³` at `η = 1 / log d`. -/
theorem ten_mul_card_bad_le {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 2 ≤ d) {C₀ : ℝ}
    (hA : zakEnergy d ζ ≤ C₀ * Real.log d) :
    10 * ((badPlaquettes d ζ (1 / Real.log d)).card : ℝ) ≤ 5 * Real.pi ^ 2 * C₀ * Real.log d ^ 3 := by
  have hd0 : 0 < d := by omega
  have h1 : (badPlaquettes d ζ (1 / Real.log d)).card ≤
      2 * ((largeEdgesR d ζ (1 / Real.log d)).card + (largeEdgesQ d ζ (1 / Real.log d)).card) :=
    card_badPlaquettes_le h hd0 (1 / Real.log d)
  have h1' : ((badPlaquettes d ζ (1 / Real.log d)).card : ℝ) ≤
      2 * (((largeEdgesR d ζ (1 / Real.log d)).card +
        (largeEdgesQ d ζ (1 / Real.log d)).card : ℕ) : ℝ) :=
    initRad_cast_le_two_mul h1
  have h2 : 4 * (((largeEdgesR d ζ (1 / Real.log d)).card +
      (largeEdgesQ d ζ (1 / Real.log d)).card : ℕ) : ℝ) ≤
      Real.pi ^ 2 * C₀ * Real.log d ^ 3 :=
    four_mul_card_large_edges_le d ζ h.norm_eq_one hd hA
  linarith [h1', h2]

end BLT

end

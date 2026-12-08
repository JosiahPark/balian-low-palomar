module

public import BLTAudit.GroundState

@[expose] public section

/-!
# Definitions that need a proved theorem

The finite-Hermite window `f_d` is defined from the ground vector `g_d` that `ground_state`
provides, so its definition, and those that use it, cannot be in `BLTAudit/Defs.lean` (which
`BLTAudit/Basic.lean` imports). They are gathered here, from the files named in the comments
below, each under the `open` and `variable` lines of its source file, and `Challenge.lean` repeats
them in the same order, after `ground_state`. The two structures state Theorem 4.1 of the note.

Keep the order: Lean names the proofs inside a definition after the first declaration of the file
that needed them, so the order decides those names, and Comparator compares them.
-/

noncomputable section

namespace BLT

section
-- from BLTAudit/Candidates.lean
open scoped Real
variable (d : ℕ) [NeZero d]

/-- The positive unit ground vector `g_d` of `G_N`, `N = d²`, chosen with `ground_state`: it
minimizes the energy of real unit vectors and is strictly positive (unique by `ground_state`). -/
def groundR : ZMod (d * d) → ℝ := Classical.choose (ground_state (N := d * d))

/-- `g_d` as a complex vector. -/
def groundC : ZMod (d * d) → ℂ := fun j => (groundR d j : ℂ)

/-- The finite-Hermite window of the note (§1), `f_d = Z⁻¹ (d⁻¹ ph (Z g_d))`. -/
def hermiteCand : ZMod (d * d) → ℂ := zakInv (fun q r => (d : ℂ)⁻¹ * ph (zak (groundC d) q r))

end

section
-- from BLTAudit/Candidates.lean
open scoped Real

/-- The finite-Hermite windows as one family over `ℕ` (`0` at `d = 0`). -/
def hermiteFam (d : ℕ) : ZMod (d * d) → ℂ := if h : d = 0 then 0 else @hermiteCand d ⟨h⟩

end

section
-- from BLTAudit/MainConditional.lean
open Filter Topology
open scoped Real

/-- `a_d` as a sequence over all `d : ℕ` (`aMin d` for `d ≠ 0`, and `0` at `d = 0`). -/
def aSeq (d : ℕ) : ℝ := if h : d = 0 then 0 else @aMin d ⟨h⟩

/-- `d² E_N(f d)` as a sequence over all `d : ℕ` (`0` at `d = 0`). -/
def ASeq (f : (d : ℕ) → ZMod (d * d) → ℂ) (d : ℕ) : ℝ :=
  if h : d = 0 then 0 else @scaledEnergy d ⟨h⟩ (f d)

end

section
-- from BLTAudit/MainOdd.lean
open Filter Topology
open scoped Real

/-- The universal lower bound, as Theorem 4.1 states it. -/
structure LowerBoundHyp : Prop where
  /-- [HL] Theorem 4.1: for every `K` there are `C` and `D` such that, for `d ≥ D`, every admissible
  `f` with `scaledEnergy f ≤ K log d` has `2π log d − 7π log log d − C ≤ scaledEnergy f`.
  Proved with no hypothesis as `lowerBound_uncond` (`BLTAudit/DischargeHL.lean`, roadmap item M10). -/
  HL : ∀ K : ℝ, ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
    ∀ f : ZMod (d * d) → ℂ, Admissible f → scaledEnergy f ≤ K * Real.log d →
      2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ scaledEnergy f

end

section
-- from BLTAudit/LowerBoundZak.lean
open scoped Real
variable {d : ℕ} [NeZero d]

/-- Theorem 4.1 in Zak coordinates. -/
structure ZakLowerBoundHyp : Prop where
  /-- [HLζ] For every `K` there are `C` and `D` such that, for `d ≥ D`, every twisted unit array `ζ`
  with `zakEnergy d ζ ≤ K log d` has `2π log d − 7π log log d − C ≤ zakEnergy d ζ`.
  Proved with no hypothesis as `zakLowerBound` (`BLTAudit/DischargeHL.lean`, roadmap item M10). -/
  HLζ : ∀ K : ℝ, ∃ C : ℝ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ ζ : ℤ × ℤ → ℂ, IsTwisted d ζ →
    zakEnergy d ζ ≤ K * Real.log d →
      2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ zakEnergy d ζ

end

end BLT

end

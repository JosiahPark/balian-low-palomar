module

public import Mathlib
public import BLTAudit.Defs

@[expose] public section

/-!
# Shared definitions for the finite Balian–Low project

Definitions (with definitional unfolding lemmas and two nonnegativity facts) following §1–§4 of
J. Park, "Relative asymptotic optimality of finite Hermite Gabor windows" (25 Sep 2026).
Other files in `BLTAudit/` should `import BLTAudit.Basic` and reuse these definitions instead of
redefining them.

Conventions: vectors in `ℂ^N` are functions `ZMod N → ℂ`; `ZMod.stdAddChar j` is
`exp (2πi j.val / N)`, so `dftU` is the unitary DFT with the paper's sign.

What this file does NOT prove: unitarity of `dftU` or `zak`, the critical Gabor criterion
`|Z_N f| = 1/d`, any property of `gaussZak` (not even summability), the standard form of `G_N`,
or any energy estimate. In particular it proves nothing toward Theorem 1.1, Theorem 4.1,
(U4), (U14) or (L19) of the paper.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace BLT

/-! ### Operators that need no finiteness -/

section Shifts

variable {N : ℕ}

@[simp] theorem transl_apply (f : ZMod N → ℂ) (j : ZMod N) : transl f j = f (j + 1) := rfl

@[simp] theorem diffOp_apply (f : ZMod N → ℂ) (j : ZMod N) : diffOp f j = f j - f (j + 1) := rfl

end Shifts

/-! ### Finite time–frequency operators on `ℂ^N` -/

section Finite

variable {N : ℕ} [NeZero N]

/-- `G_N` in standard coordinates (paper §1):
`(G_N f)(j) = (4 - 2 cos(2πj/N)) f(j) - f(j-1) - f(j+1)`. -/
def gStd (f : ZMod N → ℂ) : ZMod N → ℂ := fun j =>
  ((4 - 2 * Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * f j - f (j - 1) - f (j + 1)

@[simp] theorem modul_apply (f : ZMod N → ℂ) (j : ZMod N) :
    modul f j = ZMod.stdAddChar j * f j := rfl

theorem energy_nonneg (f : ZMod N → ℂ) : 0 ≤ energy f := by
  unfold energy
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Finite

/-! ### The finite Zak transform and the Gabor system, `N = d²` (paper §1–§2) -/

section Zak

variable {d : ℕ} [NeZero d]

end Zak

/-! ### Twisted unit arrays and the Zak energy (paper §2, §4) -/

theorem zakEnergy_nonneg (d : ℕ) (ζ : ℤ × ℤ → ℂ) : 0 ≤ zakEnergy d ζ := by
  unfold zakEnergy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### The Gaussian and its Zak transform (paper §3.1) -/

end BLT

end

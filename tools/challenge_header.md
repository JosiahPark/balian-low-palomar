# Finite Balian–Low asymptotics for Gabor windows: selected results

This is the independently auditable statement of record for the results of J. Park, "Relative
asymptotic optimality of finite Hermite Gabor windows" (25 Sep 2026;
`paper/relative_asymptotic_optimality.pdf`) selected by `comparator.json`.

Setting (§1). For `N = d²`, vectors of `ℂ^N` are functions `ZMod N → ℂ`. With the translation `T`,
the modulation `M` and the unitary DFT `F`, the critical difference energy is
`E_N(f) = ‖(I − T) f‖² + ‖(I − T) F f‖²`. A window `f` is admissible when the `d²` Gabor vectors
`T^{nd} M^{md} f`, `0 ≤ n, m < d`, are orthonormal, and `a_d` is the infimum of `d² E_N(f)` over
admissible windows (`aMin d`).

Selected results, all proved with no hypothesis beyond those written in each statement:

* §2, the Zak formulation: the critical Gabor criterion `|Z f| = 1/d`, the inverse finite Zak
  transform, admissible windows from unit-modulus arrays, and the energy identity
  `d² E_N(f) = A_d(ζ)` for the twisted continuation `ζ` of `d · Z f`;
* §4.1, (L4): the plaquette integers of a twisted unit array sum to one;
* §1: the ground vector of `G_N` among real unit vectors is strictly positive and unique up to sign;
* §3.1 and Appendix A.3: the Zak transform `F` of the Gaussian obeys the gluing laws (U1), vanishes
  at `(1/2, 1/2)`, the zero is simple and conformal (A10), and it is the only zero in `[0,1)²`;
* §3.2, Proposition 3.1 along odd `d`: the Zak energy of the Gaussian phase array is
  `2π log d + O(1)`; hence the upper bound `a_d ≤ 2π log d + C` along odd `d`;
* Theorem 4.1, the lower bound: for every `K`, every admissible window `f` with
  `d² E_N(f) ≤ K log d` has `d² E_N(f) ≥ 2π log d − 7π log log d − C` for large `d` (and the same
  for twisted unit arrays in Zak coordinates);
* Theorem 1.1, as the note states it for sufficiently large odd `d`:
  `2π log d − 7π log log d − C ≤ a_d ≤ 2π log d + C`, `a_d / log d → 2π` through odd `d`, and the
  finite-Hermite window `f_d` is admissible with `a_d ≤ d² E_N(f_d) ≤ a_d + 7π log log d + C` and
  `d² E_N(f_d) / a_d → 1`;
* extensions proved in Lean, not stated in the note: the upper bound `a_d ≤ 2π log d + C` for large
  even `d` (from the Gaussian phase array with its zero entry replaced by `1`), and with it and
  Theorem 4.1 the two-sided bound for every large `d` and the limit `a_d / log d → 2π` over all `d`.

The statements about `f_d` are along odd `d` only, as in the note. The constants are not explicit.

Conventions. `ZMod.stdAddChar j` is `e^{2πij/N}`, so `dftU` is the unitary DFT with the note's sign.
Sums over the `d × d` square in `zakEnergy` and in the total charge run over naturals `q, r < d`,
with both seams reached through the gluing rules of `IsTwisted`; there is no factor `1/2`. The
Gaussian phase array is indexed by Zak coordinates `(q, r)`; the note's grid indices are `m = r`,
`n = −q`. Constants `C`, `C'`, `C₁` and the starting dimension `D` are not explicit.

The definitions below are verbatim copies of `BLTAudit/Defs.lean`, in the same order, and the
statements are verbatim copies of the library's, each under the `open` and `variable` lines of its
source file. Some docstrings are rewritten for a reader who has not seen the development
repository. `zakIndex_bijective` is a supporting statement that the definition of `zakEquiv` uses. The
definitions after `ground_state` are verbatim copies of `BLTAudit/DefsMain.lean`, in the same order:
the finite-Hermite window is chosen with `ground_state`.
This file imports only Mathlib, never the proof library.
The `sorry` proofs are intentional Challenge placeholders; `Solution.lean` re-exports the actual
proofs, and Comparator checks their statements and axiom closures.

module

public import Mathlib

@[expose] public section

/-!
# BLTAudit

Lean 4 + Mathlib companion to J. Park, "Relative asymptotic optimality of finite Hermite Gabor
windows" (25 Sep 2026; `paper/relative_asymptotic_optimality.pdf` in this repository).

Every file under `BLTAudit/` is built automatically (lakefile globs `BLTAudit.+`), so this root
file imports nothing beyond Mathlib. The definitions that the registered statements use are in
`BLTAudit/Defs.lean`; the other shared definitions are in `BLTAudit/Basic.lean`.

This is the Palomar edition: the library of the development repository
(github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality) ported to Lean's module system.
`Challenge.lean`, `Solution.lean` and `comparator.json` select the registered results; `README.md`
says which results of the note are proved and which are not.

The library proves Theorem 1.1 of the note, which is stated for sufficiently large odd `d`
(`main_odd_uncond`, `BLTAudit/MainUnconditional.lean`), and its Theorem 4.1 (`lowerBound_uncond`,
`zakLowerBound`, `BLTAudit/DischargeHL.lean`) with no named hypothesis. As an extension not stated
in the note, it proves the upper bound for even `d` (`BLTAudit/EvenUpperBound.lean`) and hence the
two-sided bound for every large `d` and the limit over all `d` (`main_uncond`,
`BLTAudit/MainAllD.lean`).
-/

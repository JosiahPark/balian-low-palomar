# Finite Balian–Low asymptotics: Palomar edition

Lean 4 / Mathlib formalization of results from

> Josiah Park, *Relative asymptotic optimality of finite Hermite Gabor windows* (25 Sep 2026).
> The note is included at [`paper/relative_asymptotic_optimality.pdf`](paper/relative_asymptotic_optimality.pdf).

This repository packages the proof library for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission).
The library `BLTAudit/` is the Lean project of the development repository
[JosiahPark/balian-low-asymptotics-hermitian-optimality](https://github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality/tree/0de9ac0d4f761d0b1c32733a52f98f5d258458ff)
at commit `0de9ac0`, ported to Lean's module system: module headers, `public import` and
`@[expose] public section` were added, and the definitions that the registered statements use were
gathered, unchanged, into `BLTAudit/Defs.lean`. No statement or proof was changed. The development,
item by item, is recorded in that repository's `ROADMAP.md`.

**This is a partial formalization.** Theorem 1.1 of the note says that the minimal rescaled critical
Gabor energy satisfies `2π log d − 7π log log d − C ≤ a_d ≤ 2π log d + C` along odd `d`, and that the
finite-Hermite window attains it to relative order `O(log log d / log d)`. The Lean library proves
the upper bound along odd `d` and the results listed below. It does not prove the lower bound
(Theorem 4.1), the transfer to the finite-Hermite window (U14), or Theorem 1.1. The development
repository is still working on those (146 of its 166 roadmap items were done at commit `0de9ac0`).

## Registered results

`comparator.json` selects 18 declarations, re-exported by `Solution.lean` and stated independently
in `Challenge.lean`:

| Note | Lean |
| --- | --- |
| §2, the critical Gabor criterion: the Gabor system of `f` is orthonormal iff `\|Z f\| = 1/d` | `ip_gabor_orthonormal_iff_zak_norm` |
| §2, the inverse finite Zak transform, and admissible windows from unit-modulus arrays | `zak_zakInv`, `zakInv_admissible` (supporting: `zakIndex_bijective`) |
| §2, the Zak energy identity `d² E_N(f) = A_d(ζ)`, both seams included | `zak_energy_identity_of_isTwisted` |
| §4.1, (L4): the plaquette integers of a twisted unit array sum to one | `total_charge_one` |
| §1: the ground vector of `G_N` is strictly positive and unique up to sign (real vectors) | `ground_state` |
| §3.1, (U1): the Zak transform `F` of the Gaussian is a convergent series with two gluing laws | `summable_gaussZak_term`, `gaussZak_add_one_left`, `gaussZak_add_one_right` |
| Appendix A.3, (A10): `F(1/2, 1/2) = 0`, `∂_y F = i ∂_x F` and `∂_x F ≠ 0` there | `gaussZak_half_half`, `deriv_gaussZak_snd_zero`, `deriv_gaussZak_fst_zero_ne_zero` |
| Appendix A.3: `(1/2, 1/2)` is the only zero of `F` in `[0,1)²` | `gaussZeroUnique` |
| §3.1: for odd `d` the Gaussian trial window is admissible, and its rescaled energy is the Zak energy `E_h(U)` of the Gaussian phase array | `gaussCand_admissible_odd`, `gaussCand_scaledEnergy_eq` |
| Proposition 3.1, (U4), along odd `d`: `\|E_h(U) − 2π log d\| ≤ C₁` for large odd `d` | `vortex2_uncond` |
| Theorem 1.1, the upper bound along odd `d`: `a_d ≤ 2π log d + C` for large odd `d` | `aMin_le_odd_uncond` |

All are proved with only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`Solution.lean` fails the build otherwise.

## Not proved

- Theorem 4.1, the lower bound `a_d ≥ 2π log d − 7π log log d − C` (the degree lemma on the twisted
  torus and the ball-growth argument of §4.2–§4.3).
- The transfer (U14) from the Gaussian phase array to the finite-Hermite candidate `f_d`, which needs
  the oscillator approximation (A9) of Appendix A.1–A.2.
- Therefore Theorem 1.1: the limit `a_d / log d → 2π` and the relative optimality of `f_d`.

The library derives Theorem 1.1 along odd `d` from two named hypotheses, [HA] (the approximation
(A9)) and [HLζ] (Theorem 4.1 for twisted arrays), in `main_odd_of_approx_uncond`
(`BLTAudit/DischargeHZ.lean`). That conditional statement is not a registered result.

## Conventions and limits

- Vectors of `ℂ^N` are functions `ZMod N → ℂ`; `ZMod.stdAddChar j` is `e^{2πij/N}`, so `dftU` is the
  unitary DFT with the note's sign.
- `a_d` is `aMin d`, an infimum in `ℝ` over admissible windows. The family is nonempty for every
  `d ≥ 1` (`zakInv_admissible`). That the infimum is attained is not formalized.
- Sums over the `d × d` square run over naturals `q, r < d`; the seams enter through the gluing rules
  of `IsTwisted`. The note sums over residues modulo `d`.
- The Gaussian phase array is indexed by Zak coordinates `(q, r)`; the note's grid indices are
  `m = r`, `n = −q`. The note's `E_h(U)` of (U3) is `zakEnergy d (zakExt d (gaussPhase d))`.
- The ground vector is compared with real unit vectors only.
- The constants `C`, `C₁` and the starting dimension `D` are not explicit, and only odd `d` is
  treated in the two asymptotic statements.

[`formalization.yaml`](formalization.yaml) records authorship, sources, AI assistance and these
divergences.

## Layout

| Path | Contents |
| --- | --- |
| `BLTAudit/` | The proof library (one file per roadmap item of the development repository) |
| `BLTAudit/Defs.lean` | The definitions that the registered statements use, gathered from `Basic.lean` and six other files of the development repository |
| `Challenge.lean` | The statements of record, in one file that imports only Mathlib; its definitions are verbatim copies of `BLTAudit/Defs.lean`, in the same order |
| `Solution.lean` | Re-exports the selected proofs and checks their axioms at compile time |
| `comparator.json` | The Comparator configuration (18 theorems, standard axioms, nanoda enabled) |
| `tools/sync_from_dev.py` | Regenerates the library, `Challenge.lean`, `Solution.lean` and `comparator.json` from a checkout of the development repository |
| `tools/selection.json`, `tools/challenge_header.md` | The selected declarations, the docstrings and the header that `Challenge.lean` is written from |
| `DEV_COMMIT` | The commit of the development repository that the library was ported from |
| `.github/workflows/lean.yml` | Builds everything and runs `lake comparator` on every push |
| `.github/workflows/palomar-preflight.yml` | The pinned official Palomar preflight (manual dispatch) |

## Build and check

```sh
lake exe cache get
lake build
lake comparator --config comparator.json   # needs bubblewrap and the toolchain's nanoda_bin on PATH
```

## Updating from the development repository

```sh
python3 tools/sync_from_dev.py /path/to/balian-low-asymptotics-hermitian-optimality
```

This ports the library again and rewrites `BLTAudit/Defs.lean`, `Challenge.lean`, `Solution.lean`,
`comparator.json` and `DEV_COMMIT`. To register a new result, add its file and name to
`tools/selection.json` first, and add every definition its statement uses to the part marked
`"defs"`, in dependency order. Then update the commit named in this file and in
`formalization.yaml`, and the list of results in both.

The definitions have to sit in one library file, in the order `Challenge.lean` lists them. Lean
turns a proof inside a definition (for example the instance behind a real numeral `2`) into an
auxiliary theorem named after the first declaration of the file that needed it. Comparator compares
those names, so two files agree only if they list the same definitions in the same order.

## License

CC0 1.0, see [LICENSE](LICENSE). This is the license of the development repository.

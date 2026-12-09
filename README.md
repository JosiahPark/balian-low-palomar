# Finite Balian–Low asymptotics: Palomar edition

Lean 4 / Mathlib formalization of results from

> Josiah Park, *Relative asymptotic optimality of finite Hermite Gabor windows* (25 Sep 2026).
> The note is included at [`paper/relative_asymptotic_optimality.pdf`](paper/relative_asymptotic_optimality.pdf).

This repository packages the proof library for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission).
The library `BLTAudit/` is the Lean project of the development repository
[JosiahPark/balian-low-asymptotics-hermitian-optimality](https://github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality/tree/4bf014925f5d5501e0a15808d0c8a412055775a1)
at commit `4bf0149`, ported to Lean's module system: module headers, `public import` and
`@[expose] public section` were added, and the definitions that the registered statements use were
gathered, unchanged, into `BLTAudit/Defs.lean` and `BLTAudit/DefsMain.lean`. No statement or proof
was changed. The development,
item by item, is recorded in that repository's `ROADMAP.md`.

Theorem 1.1 of the note says that, for every sufficiently large odd `d`, the minimal rescaled
critical Gabor energy satisfies `2π log d − 7π log log d − C ≤ a_d ≤ 2π log d + C`, so
`a_d / log d → 2π` through odd `d`, and that the finite-Hermite window `f_d` attains `a_d` to
relative order `O(log log d / log d)`. The note proves the upper bound with the Gaussian trial
window, which is defined only for odd `d`; its Theorem 4.1 (the lower bound) is stated for odd or
even `d`.

**The library proves Theorem 1.1 as stated (odd `d`) and Theorem 4.1 with no named hypothesis**
(`main_odd_uncond`, `lowerBound_uncond`), together with the results listed below.

**Extension proved in Lean, not in the note.** For even `d` the Lean development proves the upper
bound `a_d ≤ 2π log d + C` using the Gaussian phase array with its zero entry replaced by `1`
(`aMin_le_uncond`, `BLTAudit/EvenUpperBound.lean`). Combined with Theorem 4.1 this gives the
two-sided bound for every large `d` and the limit `a_d / log d → 2π` over all `d`
(`aMin_lower_uncond`, `aMin_two_sided_uncond`, `aSeq_div_log_tendsto`, `main_uncond`). The note does
not state or prove these all-`d` results; the statements about `f_d` remain along odd `d`.

## Registered results

`comparator.json` selects 26 declarations, re-exported by `Solution.lean` and stated independently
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
| Theorem 4.1, the lower bound: for every `K`, each admissible `f` with `d² E_N(f) ≤ K log d` has `d² E_N(f) ≥ 2π log d − 7π log log d − C` for large `d`; the same for twisted unit arrays | `lowerBound_uncond`, `zakLowerBound` |
| Theorem 1.1 as stated in the note (large odd `d`) with the finite-Hermite window: `f_d` admissible, `\|d² E_N(f_d) − 2π log d\| ≤ C`, the two-sided bound for `a_d`, `d² E_N(f_d) − a_d ≤ 7π log log d + C`, `a_d / log d → 2π` and `d² E_N(f_d) / a_d → 1` through odd `d` | `main_odd_uncond` |
| *Extension proved in Lean:* the lower bound `a_d ≥ 2π log d − 7π log log d − C` and the upper bound `a_d ≤ 2π log d + C`, every large `d` | `aMin_lower_uncond`, `aMin_le_uncond`, `aMin_two_sided_uncond` |
| *Extension proved in Lean:* the limit `a_d / log d → 2π` over all `d` | `aSeq_div_log_tendsto` |
| *Extension proved in Lean:* Theorem 1.1 for every large `d` (all-`d` bound and limit, `f_d` statements along odd `d`) | `main_uncond` |

All are proved with only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`Solution.lean` fails the build otherwise.

## Scope

- The statements about the finite-Hermite window `f_d` are along odd `d` only, as in the note. For
  even `d` the upper bound comes from the Gaussian phase array with its zero entry replaced by `1`;
  this argument, and the all-`d` results that depend on it, are not in the note.
- The development repository proves more than is registered here (1549 theorems at commit `4bf0149`);
  its `ROADMAP.md` lists the items, and the seventeen ticked items that the final proof does not use.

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
- `f_d` is `hermiteCand d`, built from `groundR d`, the positive unit ground vector chosen with
  `ground_state`; `aSeq` and `ASeq` extend `a_d` and `d² E_N(f_d)` by `0` at `d = 0`.
- The constants `C`, `C'`, `C₁` and the starting dimension `D` are not explicit.

[`formalization.yaml`](formalization.yaml) records authorship, sources, AI assistance and these
divergences.

## Layout

| Path | Contents |
| --- | --- |
| `BLTAudit/` | The proof library (one file per roadmap item of the development repository) |
| `BLTAudit/Defs.lean` | The definitions that the registered statements use, gathered from `Basic.lean` and six other files of the development repository |
| `BLTAudit/DefsMain.lean` | The definitions that need a proved theorem (the finite-Hermite window, chosen with `ground_state`), the sequences `aSeq`, `ASeq`, and the structures that state Theorem 4.1 |
| `Challenge.lean` | The statements of record, in one file that imports only Mathlib; its definitions are verbatim copies of `BLTAudit/Defs.lean` and `BLTAudit/DefsMain.lean`, in the same order |
| `Solution.lean` | Re-exports the selected proofs and checks their axioms at compile time |
| `comparator.json` | The Comparator configuration (26 theorems, standard axioms, nanoda enabled) |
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

This ports the library again and rewrites `BLTAudit/Defs.lean`, `BLTAudit/DefsMain.lean`,
`Challenge.lean`, `Solution.lean`, `comparator.json`, `DEV_COMMIT`, the toolchain, the Lake manifest
and the Mathlib revision in `lakefile.toml`. To register a new result, add its file and name to
`tools/selection.json` first, and add every definition its statement uses to the part marked
`"defs"`, in dependency order (a definition that needs a proved theorem goes to the second part,
`DefsMain`). Then update the commit named in this file and in
`formalization.yaml`, and the list of results in both.

The definitions have to sit in the library files in the order `Challenge.lean` lists them. Lean
turns a proof inside a definition (for example the instance behind a real numeral `2`) into an
auxiliary theorem named after the first declaration of the file that needed it. Comparator compares
those names, so two files agree only if they list the same definitions in the same order.

## License

CC0 1.0, see [LICENSE](LICENSE). This is the license of the development repository.

module

public import Mathlib

@[expose] public section

/-!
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
-/

noncomputable section

namespace BLT

/-! ## Definitions -/

section
-- from BLTAudit/Basic.lean
open Finset
open scoped ComplexConjugate
variable {N : ℕ}

/-- Translation `(T_N f)(j) = f (j + 1)`. -/
def transl (f : ZMod N → ℂ) : ZMod N → ℂ := fun j => f (j + 1)

/-- Forward difference `D_N = I - T_N`, i.e. `(D_N f)(j) = f j - f (j + 1)`. -/
def diffOp (f : ZMod N → ℂ) : ZMod N → ℂ := fun j => f j - f (j + 1)

end

section
-- from BLTAudit/Basic.lean
open Finset
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

/-- Modulation `(M_N f)(j) = e^{2πij/N} f(j)`. -/
def modul (f : ZMod N → ℂ) : ZMod N → ℂ := fun j => ZMod.stdAddChar j * f j

/-- The unitary DFT `(F_N f)(k) = N^{-1/2} ∑_j e^{2πijk/N} f(j)`. -/
def dftU (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun k => ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ * ∑ j : ZMod N, ZMod.stdAddChar (j * k) * f j

/-- The Euclidean inner product `⟨f, g⟩ = ∑_j conj (f j) * g j`. -/
def ip (f g : ZMod N → ℂ) : ℂ := ∑ j : ZMod N, conj (f j) * g j

/-- The critical difference energy `E_N(f) = ⟨f, G_N f⟩ = ‖D_N f‖² + ‖D_N F_N f‖²`. -/
def energy (f : ZMod N → ℂ) : ℝ :=
  ∑ j : ZMod N, ‖diffOp f j‖ ^ 2 + ∑ k : ZMod N, ‖diffOp (dftU f) k‖ ^ 2

end

section
-- from BLTAudit/Basic.lean
open Finset
open scoped ComplexConjugate
variable {d : ℕ} [NeZero d]

/-- `(Z_N f)(q, r) = d^{-1/2} ∑_{b<d} e^{2πiqb/d} f(b d + r)`, in coordinates `j = b d + r`
with `0 ≤ r < d`. -/
def zak (f : ZMod (d * d) → ℂ) (q r : ZMod d) : ℂ :=
  ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ *
    ∑ b : ZMod d, ZMod.stdAddChar (q * b) * f ((b.val * d + r.val : ℕ) : ZMod (d * d))

end

section
-- from BLTAudit/Basic.lean
open Finset
open scoped ComplexConjugate

/-- The Gabor system element `T_N^{n d} M_N^{m d} f` for `N = d²`. -/
def gabor {d : ℕ} [NeZero (d * d)] (f : ZMod (d * d) → ℂ) (n m : ℕ) : ZMod (d * d) → ℂ :=
  (transl (N := d * d))^[n * d] ((modul (N := d * d))^[m * d] f)

/-- Unit-modulus arrays on `ℤ²` with the twisted gluing of §2:
`ζ(q + d, r) = ζ(q, r)` and `ζ(q, r + d) = e^{-2πiq/d} ζ(q, r)`. -/
structure IsTwisted (d : ℕ) (ζ : ℤ × ℤ → ℂ) : Prop where
  norm_eq_one : ∀ p, ‖ζ p‖ = 1
  shift_q : ∀ q r : ℤ, ζ (q + (d : ℤ), r) = ζ (q, r)
  shift_r : ∀ q r : ℤ,
    ζ (q, r + (d : ℤ)) = Complex.exp (-2 * Real.pi * Complex.I * (q : ℂ) / (d : ℂ)) * ζ (q, r)

/-- The magnetic multiplier `e^{2πir/d²}` carried by `q`-edges. -/
def mag (d : ℕ) (r : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / ((d : ℂ) ^ 2))

/-- Covariant `q`-edge number `a^q_{q,r} = Arg(e^{2πir/d²} ζ(q+1,r) conj ζ(q,r))` in `(-π, π]`. -/
def aQ (d : ℕ) (ζ : ℤ × ℤ → ℂ) (q r : ℤ) : ℝ :=
  Complex.arg (mag d r * ζ (q + 1, r) * conj (ζ (q, r)))

/-- Covariant `r`-edge number `a^r_{q,r} = Arg(ζ(q,r+1) conj ζ(q,r))` in `(-π, π]`. -/
def aR (ζ : ℤ × ℤ → ℂ) (q r : ℤ) : ℝ :=
  Complex.arg (ζ (q, r + 1) * conj (ζ (q, r)))

/-- The Zak energy `A_d(ζ)` of §2: every positive edge of the `d × d` square once, both seams
included through the gluing, no factor `1/2`. -/
def zakEnergy (d : ℕ) (ζ : ℤ × ℤ → ℂ) : ℝ :=
  ∑ q ∈ range d, ∑ r ∈ range d,
    (‖ζ ((q : ℤ), (r : ℤ) + 1) - ζ ((q : ℤ), (r : ℤ))‖ ^ 2 +
      ‖mag d (r : ℤ) * ζ ((q : ℤ) + 1, (r : ℤ)) - ζ ((q : ℤ), (r : ℤ))‖ ^ 2)

/-- `φ(x) = 2^{1/4} e^{-πx²}`. -/
def gauss (x : ℝ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * x ^ 2)

/-- The Zak transform of the Gaussian, `F(x, y) = ∑_{r ∈ ℤ} φ(x - r) e^{2πiry}`, as a `tsum`
(summable by `summable_gaussZak_term`). -/
def gaussZak (x y : ℝ) : ℂ :=
  ∑' r : ℤ, ((gauss (x - (r : ℝ)) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (y : ℂ))

end

section
-- from BLTAudit/Statements.lean
variable {d : ℕ} [NeZero d]

/-- A window `f` is admissible when the `d²` Gabor vectors `gabor f n m`, `n m < d`, are
orthonormal for `ip`. -/
def Admissible (f : ZMod (d * d) → ℂ) : Prop :=
  ∀ n m n' m' : ℕ, n < d → m < d → n' < d → m' < d →
    ip (gabor f n m) (gabor f n' m') = if n = n' ∧ m = m' then (1 : ℂ) else 0

/-- The rescaled critical energy `A_d(f) = d² E_N(f)`, `N = d²`. -/
def scaledEnergy (f : ZMod (d * d) → ℂ) : ℝ := (d : ℝ) ^ 2 * energy f

end

section
-- from BLTAudit/Statements.lean

/-- The minimal rescaled critical energy `a_d`: the infimum of `scaledEnergy` over admissible
windows. This is Mathlib's `iInf` on `ℝ`, which is `0` for an empty family; by `zakInv_admissible`
the family is nonempty for every `d ≥ 1`. -/
def aMin (d : ℕ) [NeZero d] : ℝ :=
  ⨅ f : {f : ZMod (d * d) → ℂ // Admissible (d := d) f}, scaledEnergy f.1

end

section
-- from BLTAudit/TotalCharge.lean
open Finset
open scoped ComplexConjugate

/-- The plaquette integer of (L3) for the plaquette with lower left corner `(q, r)`. -/
def plaquetteCharge (d : ℕ) (ζ : ℤ × ℤ → ℂ) (q r : ℤ) : ℤ :=
  round ((aQ d ζ q r + aR ζ (q + 1) r - aQ d ζ q (r + 1) - aR ζ q r +
    2 * Real.pi / (d : ℝ) ^ 2) / (2 * Real.pi))

end

section
-- from BLTAudit/ZakInverse.lean
open scoped Real
variable {d : ℕ} [NeZero d]

/-- The phase map `ph w = w / |w|` (and `ph 0 = 0`). -/
def ph (w : ℂ) : ℂ := w / ((‖w‖ : ℝ) : ℂ)

end

section
-- from BLTAudit/LowerBoundZak.lean
open scoped Real
variable {d : ℕ} [NeZero d]

/-- The twist factor `e^{-2πi q k / d}`. -/
def twistFactor (d : ℕ) (q k : ℤ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (q : ℂ) / (d : ℂ) * (k : ℂ))

/-- The twisted continuation of a `d × d` array `u` to `ℤ²`:
`zakExt d u (q, r) = e^{-2πi q ⌊r/d⌋ / d} · u (q mod d) (r mod d)`. -/
def zakExt (d : ℕ) [NeZero d] (u : ZMod d → ZMod d → ℂ) (p : ℤ × ℤ) : ℂ :=
  twistFactor d p.1 (p.2 / (d : ℤ)) * u (p.1 : ZMod d) (p.2 : ZMod d)

end

section
-- from BLTAudit/Candidates.lean
open scoped Real
variable (d : ℕ) [NeZero d]

/-- The Gaussian phase `U` of §3.1 on the `d × d` grid, in Zak coordinates:
`gaussPhase d q r = ph (F (r / d, (-q) / d))` with `F = gaussZak` (the note's `U_{m,n}` with
`m = r`, `n = -q`). -/
def gaussPhase (q r : ZMod d) : ℂ :=
  ph (gaussZak ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ)))

end

section
-- from BLTAudit/Candidates.lean
open scoped Real
variable {d : ℕ} [NeZero d]

/-- The uniqueness statement for the zero of the Gaussian Zak transform in `[0,1)²` (Appendix A.3):
every zero is `(1/2, 1/2)`. It is proved as `gaussZeroUnique`. -/
def GaussZeroUnique : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → gaussZak x y = 0 → x = 1 / 2 ∧ y = 1 / 2

end

section
-- from BLTAudit/FiniteZakUnitary.lean
open Finset Complex
open scoped Real
variable {d : ℕ} [NeZero d]

/-- The index map `(b, r) ↦ b d + r` of the Zak transform. -/
def zakIndex (d : ℕ) (p : ZMod d × ZMod d) : ZMod (d * d) :=
  ((p.1.val * d + p.2.val : ℕ) : ZMod (d * d))

/-- The index map `(b, r) ↦ b d + r` is a bijection from `ZMod d × ZMod d` to `ZMod (d * d)`.
A supporting statement: the definition of `zakEquiv` uses it. -/
theorem zakIndex_bijective : Function.Bijective (zakIndex d) := by
  sorry

end

section
-- from BLTAudit/ZakInverse.lean
open scoped Real
variable {d : ℕ} [NeZero d]

/-- The Zak index map `(b, r) ↦ b d + r` as an equivalence `ZMod d × ZMod d ≃ ZMod (d * d)`. -/
def zakEquiv (d : ℕ) [NeZero d] : ZMod d × ZMod d ≃ ZMod (d * d) :=
  Equiv.ofBijective (zakIndex d) zakIndex_bijective

/-- The inverse finite Zak transform,
`(Z⁻¹ G)(b d + r) = d^{-1/2} ∑_x e^{2πi b x / d} G(-x, r)` (see `zak_zakInv`). -/
def zakInv (G : ZMod d → ZMod d → ℂ) (j : ZMod (d * d)) : ℂ :=
  ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ *
    ∑ x : ZMod d, ZMod.stdAddChar (((zakEquiv d).symm j).1 * x) * G (-x) ((zakEquiv d).symm j).2

end

section
-- from BLTAudit/Candidates.lean
open scoped Real
variable (d : ℕ) [NeZero d]

/-- The Gaussian trial window `Z⁻¹ (d⁻¹ U)`, the window whose Zak transform is `d⁻¹` times the
Gaussian phase. -/
def gaussCand : ZMod (d * d) → ℂ := zakInv (fun q r => (d : ℂ)⁻¹ * gaussPhase d q r)

end

/-! ## The finite Zak formulation (§2) -/

section
-- from BLTAudit/ZakCriterionConverse.lean
variable {d : ℕ} [NeZero d]

/-- **The critical Gabor criterion (§2).** The `d²` Gabor vectors `gabor f n m`, `n m < d`, are
orthonormal for `ip` if and only if the finite Zak transform has constant modulus `|Z f| = 1/d`. -/
theorem ip_gabor_orthonormal_iff_zak_norm (f : ZMod (d * d) → ℂ) :
    (∀ n m n' m' : ℕ, n < d → m < d → n' < d → m' < d →
      ip (gabor f n m) (gabor f n' m') = if n = n' ∧ m = m' then (1 : ℂ) else 0) ↔
      ∀ q r : ZMod d, ‖zak f q r‖ = 1 / (d : ℝ) := by
  sorry

end

section
-- from BLTAudit/ZakInverse.lean
open scoped Real
variable {d : ℕ} [NeZero d]

/-- **The inverse finite Zak transform (§2).** `Z (Z⁻¹ G) = G` for every array `G` on
`ZMod d × ZMod d`. -/
theorem zak_zakInv (G : ZMod d → ZMod d → ℂ) (q r : ZMod d) : zak (zakInv G) q r = G q r := by
  sorry

/-- **Windows from unit-modulus arrays (§2).** For a unit-modulus array `u` on `ZMod d × ZMod d`,
the window `Z⁻¹ (d⁻¹ u)`, whose Zak transform is `d⁻¹ u` by `zak_zakInv`, is admissible. In
particular admissible windows exist for every `d ≥ 1`. -/
theorem zakInv_admissible (u : ZMod d → ZMod d → ℂ) (hu : ∀ q r, ‖u q r‖ = 1) :
    Admissible (zakInv (fun q r => (d : ℂ)⁻¹ * u q r)) := by
  sorry

end

section
-- from BLTAudit/ZakEnergyIdentity.lean
variable {d : ℕ} [NeZero d]

/-- **The Zak energy identity (§2).** If the twisted array `ζ` equals `d · Z f` on the square
`0 ≤ q, r < d`, then `d² E_N(f) = A_d(ζ)`. The unit-modulus field of `IsTwisted` is not used. -/
theorem zak_energy_identity_of_isTwisted (f : ZMod (d * d) → ℂ) (ζ : ℤ × ℤ → ℂ)
    (hζ : ∀ q r : ℕ, q < d → r < d →
      ζ ((q : ℤ), (r : ℤ)) = (d : ℂ) * zak f (q : ZMod d) (r : ZMod d))
    (h : IsTwisted d ζ) : (d : ℝ) ^ 2 * energy f = zakEnergy d ζ := by
  sorry

end

/-! ## Total charge one (§4.1) -/

section
-- from BLTAudit/TotalCharge.lean
open Finset
open scoped ComplexConjugate

/-- **Total charge one, (L4).** For a twisted unit array with `0 < d`, the plaquette integers of
(L3) over the square `0 ≤ q, r < d` sum to `1`. -/
theorem total_charge_one {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) :
    ∑ q ∈ range d, ∑ r ∈ range d, plaquetteCharge d ζ (q : ℤ) (r : ℤ) = 1 := by
  sorry

end

/-! ## The ground vector (§1) -/

section
-- from BLTAudit/GroundState.lean
variable {N : ℕ} [NeZero N]

/-- **The ground vector (§1).** `E_N` restricted to real unit vectors has a minimizer `w` with
`0 < w j` for every `j`, and every minimizer is `w` or `−w`. Only real vectors are compared. -/
theorem ground_state : ∃ w : ZMod N → ℝ,
    (∑ j, w j ^ 2 = 1 ∧ ∀ u : ZMod N → ℝ, ∑ j, u j ^ 2 = 1 →
      energy (fun j => (w j : ℂ)) ≤ energy (fun j => (u j : ℂ))) ∧
    (∀ j, 0 < w j) ∧
    ∀ v : ZMod N → ℝ, (∑ j, v j ^ 2 = 1 ∧ ∀ u : ZMod N → ℝ, ∑ j, u j ^ 2 = 1 →
      energy (fun j => (v j : ℂ)) ≤ energy (fun j => (u j : ℂ))) → v = w ∨ v = -w := by
  sorry

end

/-! ## The finite-Hermite window, the sequences and Theorem 4.1 as a statement -/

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

/-! ## The Zak transform of the Gaussian (§3.1, Appendix A.3) -/

section
-- from BLTAudit/ZakTheta.lean

/-- The series that defines `gaussZak x y` is summable, so the `tsum` in `gaussZak` is its sum. -/
theorem summable_gaussZak_term (x y : ℝ) :
    Summable (fun r : ℤ => ((gauss (x - (r : ℝ)) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (y : ℂ))) := by
  sorry

end

section
-- from BLTAudit/ZakGluing.lean

/-- **(U1), first gluing law.** `F(x + 1, y) = e^{2πiy} F(x, y)`. -/
theorem gaussZak_add_one_left (x y : ℝ) :
    gaussZak (x + 1) y = Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) * gaussZak x y := by
  sorry

/-- **(U1), second gluing law.** `F(x, y + 1) = F(x, y)`. -/
theorem gaussZak_add_one_right (x y : ℝ) : gaussZak x (y + 1) = gaussZak x y := by
  sorry

end

section
-- from BLTAudit/ZakZero.lean

/-- **The Zak zero (§3.1).** `F(1/2, 1/2) = 0`. -/
theorem gaussZak_half_half : gaussZak (1 / 2) (1 / 2) = 0 := by
  sorry

end

section
-- from BLTAudit/ZakConformal.lean

/-- **The zero is conformal, (A10).** At `(1/2, 1/2)`, `∂_y F = i ∂_x F`. -/
theorem deriv_gaussZak_snd_zero :
    deriv (fun t : ℝ => gaussZak (1 / 2) t) (1 / 2) =
      Complex.I * deriv (fun s : ℝ => gaussZak s (1 / 2)) (1 / 2) := by
  sorry

end

section
-- from BLTAudit/ZakDerivNonzero.lean

/-- **The zero is simple, (A10).** `∂_x F(1/2, 1/2) ≠ 0`. Since Mathlib's `deriv` is `0` where a
function is not differentiable, this also says that the derivative exists. -/
theorem deriv_gaussZak_fst_zero_ne_zero :
    deriv (fun s : ℝ => gaussZak s (1 / 2)) (1 / 2) ≠ 0 := by
  sorry

end

section
-- from BLTAudit/GaussZeroUniqueProof.lean

/-- **Uniqueness of the Zak zero (Appendix A.3).** In the half-open unit square the only zero of
`F = gaussZak` is `(1/2, 1/2)`. -/
theorem gaussZeroUnique : GaussZeroUnique := by
  sorry

end

/-! ## The Gaussian trial window and the upper bound along odd `d` (§3.2, Theorem 1.1) -/

section
-- from BLTAudit/DischargeHZ.lean
open Filter Topology
open scoped Real

/-- For odd `d` the Gaussian trial window is admissible: the grid `(r/d, -q/d)` misses the zero
`(1/2, 1/2)`, so the Gaussian phase array has unit modulus. -/
theorem gaussCand_admissible_odd {d : ℕ} [NeZero d] (hodd : Odd d) : Admissible (gaussCand d) := by
  sorry

end

section
-- from BLTAudit/GaussVortexZak.lean
open scoped Real
variable {d : ℕ} [NeZero d]

/-- The rescaled energy of the Gaussian trial window is the Zak energy of the twisted continuation
of the Gaussian phase array, the note's `E_h(U)` of (U3). -/
theorem gaussCand_scaledEnergy_eq :
    scaledEnergy (gaussCand d) = zakEnergy d (zakExt d (gaussPhase d)) := by
  sorry

end

section
-- from BLTAudit/DischargeHZ.lean
open Filter Topology
open scoped Real

/-- **Proposition 3.1, (U4), along odd `d`.** There are `C₁` and `D` such that
`|E_h(U) − 2π log d| ≤ C₁` for every odd `d ≥ D`, where `E_h(U)` is the Zak energy of the twisted
continuation of the Gaussian phase array. The constants are not explicit. -/
theorem vortex2_uncond :
    ∃ C₁ : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      |zakEnergy d (zakExt d (gaussPhase d)) - 2 * Real.pi * Real.log d| ≤ C₁ := by
  sorry

/-- **The upper bound of Theorem 1.1 along odd `d`.** There are `C` and `D` such that
`a_d ≤ 2π log d + C` for every odd `d ≥ D`. -/
theorem aMin_le_odd_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
      aMin d ≤ 2 * π * Real.log d + C := by
  sorry

end

/-! ## Theorem 4.1 and Theorem 1.1 -/

section
-- from BLTAudit/DischargeHL.lean
open scoped Real

/-- **Theorem 4.1 for twisted unit arrays, [HLζ].** For every `K` there are `C` and `D` such
that for `d ≥ D` every twisted unit array `ζ` with `A_d(ζ) ≤ K log d` has
`2π log d − 7π log log d − C ≤ A_d(ζ)`. -/
theorem zakLowerBound : ZakLowerBoundHyp := by
  sorry

/-- **Theorem 4.1.** For every `K` there are `C` and `D` such that for `d ≥ D` every admissible
window `f` with `d² E_N(f) ≤ K log d` has `2π log d − 7π log log d − C ≤ d² E_N(f)`. -/
theorem lowerBound_uncond : LowerBoundHyp := by
  sorry

end

section
-- from BLTAudit/DimensionCoverage.lean
open Filter Topology
open scoped Real

/-- **The lower bound for `a_d`, every large `d` (extension of Theorem 1.1, proved in Lean).**
There are `C` and `D` such that `2π log d − 7π log log d − C ≤ a_d` for every `d ≥ D`, odd or even.
The note's Theorem 1.1 states this bound for large odd `d`; for every `d` it follows from
Theorem 4.1, which the note states for odd or even `d`, together with the even-`d` upper bound
`aMin_le_uncond` proved in Lean. -/
theorem aMin_lower_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ aMin d := by
  sorry

end

section
-- from BLTAudit/EvenUpperBound.lean
open scoped Real

/-- **The upper bound for `a_d`, every large `d` (extension of Theorem 1.1, proved in Lean).**
There are `C` and `D` such that `a_d ≤ 2π log d + C` for every `d ≥ D`, odd or even. The note's
Theorem 1.1 states this bound for large odd `d` only; for even `d` the Lean development uses the
Gaussian phase array with its zero entry replaced by `1`, an argument not in the note. -/
theorem aMin_le_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → aMin d ≤ 2 * π * Real.log d + C := by
  sorry

end

section
-- from BLTAudit/MainUnconditional.lean
open Filter Topology
open scoped Real

/-- **Theorem 1.1 as stated in the note (sufficiently large odd `d`), with the finite-Hermite
window.** For large odd `d`, `f_d` is admissible, `|d² E_N(f_d) − 2π log d| ≤ C`, `a_d` obeys the
two-sided bound, `a_d ≤ d² E_N(f_d)` and `d² E_N(f_d) − a_d ≤ 7π log log d + C' + C`; and along odd
`d`, `a_d / log d → 2π` and `d² E_N(f_d) / a_d → 1`. The constants are not explicit. -/
theorem main_odd_uncond :
    ∃ C : ℝ, ∃ C' : ℝ, ∃ D : ℕ,
      (∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
        Admissible (hermiteCand d) ∧
        |scaledEnergy (hermiteCand d) - 2 * π * Real.log d| ≤ C ∧
        2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C' ≤ aMin d ∧
        aMin d ≤ 2 * π * Real.log d + C ∧
        aMin d ≤ scaledEnergy (hermiteCand d) ∧
        scaledEnergy (hermiteCand d) - aMin d ≤ 7 * π * Real.log (Real.log d) + C' + C) ∧
      Tendsto (fun k : ℕ => aSeq (2 * k + 1) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop
        (𝓝 (2 * π)) ∧
      Tendsto (fun k : ℕ => ASeq hermiteFam (2 * k + 1) / aSeq (2 * k + 1)) atTop (𝓝 1) := by
  sorry

end

section
-- from BLTAudit/MainAllD.lean
open Filter Topology
open scoped Real

/-- **The two-sided bound for `a_d`, every large `d` (extension of Theorem 1.1, proved in
Lean).** There are `C` and `D` such that `2π log d − 7π log log d − C ≤ a_d ≤ 2π log d + C` for
every `d ≥ D`, odd or even. The note's Theorem 1.1 states it for large odd `d`; the even case rests
on the even-`d` upper bound proved in Lean. -/
theorem aMin_two_sided_uncond :
    ∃ C : ℝ, ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d →
      2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ aMin d ∧
        aMin d ≤ 2 * π * Real.log d + C := by
  sorry

/-- **The limit `a_d / log d → 2π` over all `d` (extension of Theorem 1.1, proved in Lean).**
The note's Theorem 1.1 gives this limit as `d` tends to infinity through odd integers. -/
theorem aSeq_div_log_tendsto :
    Tendsto (fun d : ℕ => aSeq d / Real.log d) atTop (𝓝 (2 * π)) := by
  sorry

/-- **Theorem 1.1 extended to every large `d` (proved in Lean).** The two-sided bound for every
large `d`, the limit `a_d / log d → 2π` over all `d`, and, along odd `d`, the finite-Hermite window
`f_d` is admissible with `a_d ≤ d² E_N(f_d) ≤ a_d + 7π log log d + C` and
`d² E_N(f_d) / a_d → 1`. The note's Theorem 1.1 is stated for sufficiently large odd `d`
(`main_odd_uncond`); the statements for even `d` are extensions proved in the Lean development.
The constants are not explicit. -/
theorem main_uncond :
    ∃ C : ℝ, ∃ D : ℕ,
      (∀ (d : ℕ) [NeZero d], D ≤ d →
        2 * π * Real.log d - 7 * π * Real.log (Real.log d) - C ≤ aMin d ∧
          aMin d ≤ 2 * π * Real.log d + C) ∧
      Tendsto (fun d : ℕ => aSeq d / Real.log d) atTop (𝓝 (2 * π)) ∧
      (∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
        Admissible (hermiteCand d) ∧
          aMin d ≤ scaledEnergy (hermiteCand d) ∧
          scaledEnergy (hermiteCand d) - aMin d ≤ 7 * π * Real.log (Real.log d) + C) ∧
      Tendsto (fun k : ℕ => ASeq hermiteFam (2 * k + 1) / aSeq (2 * k + 1)) atTop (𝓝 1) := by
  sorry

end

end BLT

end

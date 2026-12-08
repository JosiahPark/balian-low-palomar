module

public import Mathlib

@[expose] public section

/-!
# Definitions used by the statements selected for Palomar

The definitions that the statements of `Challenge.lean` use, gathered from the files named in the
comments below, each under the `open` and `variable` lines of its source file. `Challenge.lean`
repeats them in the same order. The Lean text of every definition is that of the development
repository; some docstrings are rewritten. `zakIndex_bijective`, with the two lemmas its proof
uses, is here because the definition of `zakEquiv` needs it. The definitions that need a proved
theorem (the finite-Hermite window) are in `BLTAudit/DefsMain.lean`.

Keep the order: Lean names the proofs inside a definition after the first declaration of the file
that needed them, so the order decides those names, and Comparator compares them.
-/

noncomputable section

namespace BLT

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

theorem zakIndex_lt (b r : ZMod d) : b.val * d + r.val < d * d := by
  have hb := ZMod.val_lt b
  have hr := ZMod.val_lt r
  have : (b.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d hb
  nlinarith

theorem zakIndex_injective : Function.Injective (zakIndex d) := by
  rintro ⟨b, r⟩ ⟨b', r'⟩ h
  simp only [zakIndex, ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (zakIndex_lt b r), Nat.mod_eq_of_lt (zakIndex_lt b' r')] at h
  have hr : r.val = r'.val := by
    have h2 := congrArg (· % d) h
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt (ZMod.val_lt r),
      Nat.mod_eq_of_lt (ZMod.val_lt r')] at h2
    exact h2
  have hb : b.val = b'.val := by
    rw [hr] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne d)) (Nat.add_right_cancel h)
  simp only [Prod.mk.injEq]
  exact ⟨ZMod.val_injective d hb, ZMod.val_injective d hr⟩

/-- The index map `(b, r) ↦ b d + r` is a bijection from `ZMod d × ZMod d` to `ZMod (d * d)`.
A supporting statement: the definition of `zakEquiv` uses it. -/
theorem zakIndex_bijective : Function.Bijective (zakIndex d) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨zakIndex_injective, by simp [ZMod.card]⟩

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

end BLT

end

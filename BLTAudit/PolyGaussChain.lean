module

public import BLTAudit.Basic
public import BLTAudit.OscillatorGaussian
public import BLTAudit.QuasimodePositive
public import BLTAudit.OscillatorQuasimode
public import BLTAudit.CentredDifference

@[expose] public section

/-!
# L3e1. Polynomial–Gaussian derivative chains

For a real polynomial `P` let `polyPhi P y = P(y) φ(y)` with `φ(y) = e^{−πy²}` (`oscPhi` of D1), and
`phiStep P = P′ − 2π X P`, so that `(P φ)′ = (phiStep P) φ`. This file proves:

* `hasDerivAt_polyPhi`: `HasDerivAt (polyPhi P) (polyPhi (phiStep P) y) y` for every `y`;
* `hasDerivAt_polyChain`: with `polyChain P k = phiStep^[k] P`, the function `polyPhi (polyChain P k)` has
  derivative `polyPhi (polyChain P (k + 1))` everywhere, for every `k`; `polyChain_chain` is the case `k < 6` in
  the form of the hypothesis of `centred_difference_of_hasDerivAt` (L3b), and `polyPhi_centred_difference` is
  that lemma applied to `F k = polyPhi (polyChain P k)`;
* the identifications `polyPhi 1 = oscPhi`, `polyPhi (polyChain 1 1) = oscPhiD`, `polyPhi (polyChain 1 2) = oscPhiDD`,
  `polyPhi (polyChain 1 3) = oscPhiD3`, `polyPhi (polyChain 1 4) = oscPhiD4`, and for the polynomial `qPoly` of
  `quasiQ` (L2a; `eval_qPoly`): `polyPhi qPoly = quasiPsi`, `polyPhi (polyChain qPoly 1) = quasiPsiD`,
  `polyPhi (polyChain qPoly 2) = quasiPsiDD`. These follow from the explicit chains of D1 and L2c by
  uniqueness of derivatives (`polyPhi_chain_succ_eq`), with no polynomial arithmetic.

What this file does NOT prove: any bound on `polyPhi P` (Gaussian bounds are L3e2), the sixth-derivative bound
`M` needed by `polyPhi_centred_difference`, the pointwise residual (L3e3) or the residual bound (L3e6). It
proves nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- `polyPhi P y = P(y) e^{−πy²}`. -/
def polyPhi (P : Polynomial ℝ) (y : ℝ) : ℝ := P.eval y * oscPhi y

/-- `phiStep P = P′ − 2π X P`, so that `(P φ)′ = (phiStep P) φ`. -/
def phiStep (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative P - Polynomial.C (2 * π) * Polynomial.X * P

/-- `polyChain P k = phiStep^[k] P`: `polyPhi (polyChain P k)` is the `k`-th derivative of `polyPhi P`. -/
def polyChain (P : Polynomial ℝ) (k : ℕ) : Polynomial ℝ := phiStep^[k] P

theorem polyChain_zero (P : Polynomial ℝ) : polyChain P 0 = P := rfl

theorem polyChain_succ (P : Polynomial ℝ) (k : ℕ) :
    polyChain P (k + 1) = phiStep (polyChain P k) := by
  first
    | exact Function.iterate_succ_apply' phiStep k P
    | (unfold polyChain; exact Function.iterate_succ_apply' phiStep k P)
    | simp only [polyChain, Function.iterate_succ_apply']

theorem hasDerivAt_polyPhi (P : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (polyPhi P) (polyPhi (phiStep P) y) y := by
  have h := hasDerivAt_mul_oscPhi (P.hasDerivAt y)
  show HasDerivAt (fun s : ℝ => P.eval s * oscPhi s) _ y
  refine h.congr_deriv ?_
  simp only [polyPhi, phiStep, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] <;> ring

theorem hasDerivAt_polyChain (P : Polynomial ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (polyPhi (polyChain P k)) (polyPhi (polyChain P (k + 1)) t) t := by
  rw [polyChain_succ]
  exact hasDerivAt_polyPhi _ t

/-- The chain in the form of the hypothesis of `centred_difference_of_hasDerivAt` (L3b). -/
theorem polyChain_chain (P : Polynomial ℝ) :
    ∀ k, k < 6 → ∀ t, HasDerivAt (polyPhi (polyChain P k)) (polyPhi (polyChain P (k + 1)) t) t :=
  fun k _ t => hasDerivAt_polyChain P k t

/-- L3b applied to `polyPhi P`: the centred second difference to fourth order. -/
theorem polyPhi_centred_difference (P : Polynomial ℝ) {x h M : ℝ} (hh : 0 ≤ h)
    (hM : ∀ y ∈ Set.Icc (x - h) (x + h), |polyPhi (polyChain P 6) y| ≤ M) :
    |polyPhi P (x + h) + polyPhi P (x - h) - 2 * polyPhi P x - h ^ 2 * polyPhi (polyChain P 2) x
      - h ^ 4 * polyPhi (polyChain P 4) x / 12| ≤ M * h ^ 6 / 360 := by
  have hc := centred_difference_of_hasDerivAt (F := fun k => polyPhi (polyChain P k)) hh
    (fun k _ t => hasDerivAt_polyChain P k t) hM
  first
    | exact hc
    | (simp only [polyChain_zero] at hc; exact hc)

/-- Identification by uniqueness of derivatives: if `polyPhi (polyChain P k) = f` and `f′ = f'`, then
`polyPhi (polyChain P (k + 1)) = f'`. -/
theorem polyPhi_chain_succ_eq {P : Polynomial ℝ} {k : ℕ} {f f' : ℝ → ℝ}
    (hf : polyPhi (polyChain P k) = f) (hd : ∀ y, HasDerivAt f (f' y) y) :
    polyPhi (polyChain P (k + 1)) = f' := by
  funext y
  have h1 := hasDerivAt_polyChain P k y
  rw [hf] at h1
  exact h1.unique (hd y)

theorem polyPhi_one : polyPhi 1 = oscPhi := by
  funext y
  simp only [polyPhi, Polynomial.eval_one, one_mul]

theorem polyPhi_chain_one_one : polyPhi (polyChain 1 1) = oscPhiD :=
  polyPhi_chain_succ_eq (k := 0) (f := oscPhi) (f' := oscPhiD)
    (by rw [polyChain_zero]; exact polyPhi_one) hasDerivAt_oscPhi

theorem polyPhi_chain_one_two : polyPhi (polyChain 1 2) = oscPhiDD :=
  polyPhi_chain_succ_eq (k := 1) (f := oscPhiD) (f' := oscPhiDD) polyPhi_chain_one_one
    hasDerivAt_oscPhiD

theorem polyPhi_chain_one_three : polyPhi (polyChain 1 3) = oscPhiD3 :=
  polyPhi_chain_succ_eq (k := 2) (f := oscPhiDD) (f' := oscPhiD3) polyPhi_chain_one_two
    hasDerivAt_oscPhiDD

theorem polyPhi_chain_one_four : polyPhi (polyChain 1 4) = oscPhiD4 :=
  polyPhi_chain_succ_eq (k := 3) (f := oscPhiD3) (f' := oscPhiD4) polyPhi_chain_one_three
    hasDerivAt_oscPhiD3

/-- The polynomial `π³X⁴/6 − π²X²/4 + π/32` of `quasiQ` (L2a). -/
def qPoly : Polynomial ℝ :=
  Polynomial.C (π ^ 3 / 6) * Polynomial.X ^ 4 - Polynomial.C (π ^ 2 / 4) * Polynomial.X ^ 2
    + Polynomial.C (π / 32)

theorem eval_qPoly (y : ℝ) : qPoly.eval y = quasiQ y := by
  simp only [qPoly, quasiQ, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] <;> ring

theorem polyPhi_qPoly : polyPhi qPoly = quasiPsi := by
  funext y
  show qPoly.eval y * oscPhi y = quasiQ y * oscPhi y
  rw [eval_qPoly]

theorem polyPhi_chain_qPoly_one : polyPhi (polyChain qPoly 1) = quasiPsiD :=
  polyPhi_chain_succ_eq (k := 0) (f := quasiPsi) (f' := quasiPsiD)
    (by rw [polyChain_zero]; exact polyPhi_qPoly) hasDerivAt_quasiPsi

theorem polyPhi_chain_qPoly_two : polyPhi (polyChain qPoly 2) = quasiPsiDD :=
  polyPhi_chain_succ_eq (k := 1) (f := quasiPsiD) (f' := quasiPsiDD) polyPhi_chain_qPoly_one
    hasDerivAt_quasiPsiD

end BLT

end

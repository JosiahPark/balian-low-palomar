module

public import BLTAudit.Basic
public import BLTAudit.OscillatorGaussian
public import BLTAudit.QuasimodePositive

@[expose] public section

/-!
# L2c. The quasimode identity of Appendix A.2

With `φ(x) = e^{−πx²}` (`oscPhi` of D1), `q = quasiQ` of L2a and `ψ = q φ` (`quasiPsi`), this file
proves, pointwise in `x : ℝ`:

* explicit `HasDerivAt` chains `φ″ → φ‴ → φ⁗` (`hasDerivAt_oscPhiDD`, `hasDerivAt_oscPhiD3`; `φ′, φ″`
  are D1) and `ψ → ψ′ → ψ″` (`hasDerivAt_quasiPsi`, `hasDerivAt_quasiPsiD`), each derivative being an
  explicit polynomial times `φ`;
* `quasimode_identity`: `−ψ″ + 4π²x²ψ − 2πψ = φ⁗/12 + (4π⁴/3) x⁴ φ − (π²/2) φ`, that is,
  `(H₀ − 2π) ψ = −(A + π²/2) φ` with `A f = −f⁗/12 − (4π⁴/3) x⁴ f`;
* the two displayed formulas of A.2: `A φ = (−(8/3)π⁴x⁴ + 4π³x² − π²) φ` (`quasiA_oscPhi`) and
  `(H₀ − 2π) ψ = ((8/3)π⁴x⁴ − 4π³x² + π²/2) φ` (`quasiH0_psi`);
* `quasimode_identity_const_mul`: the same identity for `c φ` and `c ψ`, so for the paper's
  `ϕ = gauss = 2^{1/4} φ` (`gauss_eq_mul_oscPhi` of D1).

Correction of the roadmap item: L2 and L2c wrote `A f = −f⁗/12 − (π⁴/3) x⁴ f`. With that `A` the
identity is false (the two sides differ by `π⁴x⁴φ`). The paper's (A5) has `−(4/3) π⁴ x⁴ f`, which is
what `4h⁻² sin²(πhx) = 4π²x² − (4/3) π⁴ h² x⁴ + O(h⁴)` gives, and the paper's two displayed formulas
hold with it; this file proves the identity with `4/3`.

What this file does NOT prove: `H₀` and `A` are not defined as operators, and Mathlib's `deriv` is
not used (only `HasDerivAt` with explicit values); nothing about the expansion (A5), the finite
operator `Q_d`, the residual bound (A6) (L3) or later items. It proves nothing toward [HA], [HU],
[HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- The product rule against `φ`: `(P φ)′ = (P′ − 2π x P) φ`. -/
theorem hasDerivAt_mul_oscPhi {P : ℝ → ℝ} {P' x : ℝ} (h : HasDerivAt P P' x) :
    HasDerivAt (fun s : ℝ => P s * oscPhi s) ((P' - 2 * π * x * P x) * oscPhi x) x := by
  have h1 := h.mul (hasDerivAt_oscPhi x)
  refine h1.congr_deriv ?_
  unfold oscPhiD
  ring

/-- Derivative of a real polynomial of degree at most six (Horner form). -/
theorem hasDerivAt_poly6 (a0 a1 a2 a3 a4 a5 a6 x : ℝ) :
    HasDerivAt (fun s : ℝ => a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5
        + a6 * s ^ 6)
      (a1 + 2 * a2 * x + 3 * a3 * x ^ 2 + 4 * a4 * x ^ 3 + 5 * a5 * x ^ 4 + 6 * a6 * x ^ 5) x := by
  have h6 := ((hasDerivAt_id' x).mul_const a6).const_add a5
  have h5 := ((hasDerivAt_id' x).mul h6).const_add a4
  have h4 := ((hasDerivAt_id' x).mul h5).const_add a3
  have h3 := ((hasDerivAt_id' x).mul h4).const_add a2
  have h2 := ((hasDerivAt_id' x).mul h3).const_add a1
  have h1 := ((hasDerivAt_id' x).mul h2).const_add a0
  have hfun : (fun s : ℝ => a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5
      + a6 * s ^ 6) =
      fun s : ℝ => a0 + s * (a1 + s * (a2 + s * (a3 + s * (a4 + s * (a5 + s * a6))))) := by
    funext s
    ring
  -- `HasDerivAt.mul` states the product as `c * d` in the function ring; unfold it pointwise.
  try simp only [Pi.mul_apply] at h1
  first
    | (rw [hfun]
       exact h1.congr_deriv (by (try simp only [Pi.mul_apply]); ring))
    | (convert h1 using 1 <;>
        (first
          | (funext s; (try simp only [Pi.mul_apply]); ring)
          | ((try simp only [Pi.mul_apply]); ring)))

/-- `φ‴(x) = (12π²x − 8π³x³) φ(x)`. -/
def oscPhiD3 (x : ℝ) : ℝ := (12 * π ^ 2 * x - 8 * π ^ 3 * x ^ 3) * oscPhi x

/-- `φ⁗(x) = (12π² − 48π³x² + 16π⁴x⁴) φ(x)`. -/
def oscPhiD4 (x : ℝ) : ℝ := (12 * π ^ 2 - 48 * π ^ 3 * x ^ 2 + 16 * π ^ 4 * x ^ 4) * oscPhi x

/-- `ψ = q φ`, the correction of A.2. -/
def quasiPsi (x : ℝ) : ℝ := quasiQ x * oscPhi x

/-- `ψ′(x) = (−π⁴x⁵/3 + 7π³x³/6 − 9π²x/16) φ(x)`. -/
def quasiPsiD (x : ℝ) : ℝ :=
  (-(π ^ 4) * x ^ 5 / 3 + 7 * π ^ 3 * x ^ 3 / 6 - 9 * π ^ 2 * x / 16) * oscPhi x

/-- `ψ″(x) = (2π⁵x⁶/3 − 4π⁴x⁴ + 37π³x²/8 − 9π²/16) φ(x)`. -/
def quasiPsiDD (x : ℝ) : ℝ :=
  (2 * π ^ 5 * x ^ 6 / 3 - 4 * π ^ 4 * x ^ 4 + 37 * π ^ 3 * x ^ 2 / 8 - 9 * π ^ 2 / 16) * oscPhi x

theorem hasDerivAt_oscPhiDD (x : ℝ) : HasDerivAt oscPhiDD (oscPhiD3 x) x := by
  have h := hasDerivAt_mul_oscPhi (hasDerivAt_poly6 (-(2 * π)) 0 (4 * π ^ 2) 0 0 0 0 x)
  have hf : oscPhiDD = fun s : ℝ => ((-(2 * π)) + 0 * s + 4 * π ^ 2 * s ^ 2 + 0 * s ^ 3
      + 0 * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6) * oscPhi s := by
    funext s
    simp only [oscPhiDD]
    ring
  rw [hf]
  exact h.congr_deriv (by simp only [oscPhiD3]; ring)

theorem hasDerivAt_oscPhiD3 (x : ℝ) : HasDerivAt oscPhiD3 (oscPhiD4 x) x := by
  have h := hasDerivAt_mul_oscPhi (hasDerivAt_poly6 0 (12 * π ^ 2) 0 (-(8 * π ^ 3)) 0 0 0 x)
  have hf : oscPhiD3 = fun s : ℝ => (0 + 12 * π ^ 2 * s + 0 * s ^ 2 + (-(8 * π ^ 3)) * s ^ 3
      + 0 * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6) * oscPhi s := by
    funext s
    simp only [oscPhiD3]
    ring
  rw [hf]
  exact h.congr_deriv (by simp only [oscPhiD4]; ring)

theorem hasDerivAt_quasiPsi (x : ℝ) : HasDerivAt quasiPsi (quasiPsiD x) x := by
  have h := hasDerivAt_mul_oscPhi
    (hasDerivAt_poly6 (π / 32) 0 (-(π ^ 2 / 4)) 0 (π ^ 3 / 6) 0 0 x)
  have hf : quasiPsi = fun s : ℝ => (π / 32 + 0 * s + (-(π ^ 2 / 4)) * s ^ 2 + 0 * s ^ 3
      + π ^ 3 / 6 * s ^ 4 + 0 * s ^ 5 + 0 * s ^ 6) * oscPhi s := by
    funext s
    simp only [quasiPsi, quasiQ]
    ring
  rw [hf]
  exact h.congr_deriv (by simp only [quasiPsiD]; ring)

theorem hasDerivAt_quasiPsiD (x : ℝ) : HasDerivAt quasiPsiD (quasiPsiDD x) x := by
  have h := hasDerivAt_mul_oscPhi
    (hasDerivAt_poly6 0 (-(9 * π ^ 2 / 16)) 0 (7 * π ^ 3 / 6) 0 (-(π ^ 4 / 3)) 0 x)
  have hf : quasiPsiD = fun s : ℝ => (0 + (-(9 * π ^ 2 / 16)) * s + 0 * s ^ 2
      + 7 * π ^ 3 / 6 * s ^ 3 + 0 * s ^ 4 + (-(π ^ 4 / 3)) * s ^ 5 + 0 * s ^ 6) * oscPhi s := by
    funext s
    simp only [quasiPsiD]
    ring
  rw [hf]
  exact h.congr_deriv (by simp only [quasiPsiDD]; ring)

/-- `(H₀ − 2π) ψ = −(A + π²/2) φ` with `A f = −f⁗/12 − (4π⁴/3) x⁴ f`, pointwise. -/
theorem quasimode_identity (x : ℝ) :
    -quasiPsiDD x + 4 * π ^ 2 * x ^ 2 * quasiPsi x - 2 * π * quasiPsi x =
      oscPhiD4 x / 12 + 4 * π ^ 4 / 3 * x ^ 4 * oscPhi x - π ^ 2 / 2 * oscPhi x := by
  simp only [quasiPsiDD, quasiPsi, quasiQ, oscPhiD4]
  ring

/-- The paper's `A φ = (−(8/3)π⁴x⁴ + 4π³x² − π²) φ`. -/
theorem quasiA_oscPhi (x : ℝ) :
    -(oscPhiD4 x / 12) - 4 * π ^ 4 / 3 * x ^ 4 * oscPhi x =
      (-(8 / 3) * π ^ 4 * x ^ 4 + 4 * π ^ 3 * x ^ 2 - π ^ 2) * oscPhi x := by
  simp only [oscPhiD4]
  ring

/-- The paper's `(H₀ − 2π) ψ = ((8/3)π⁴x⁴ − 4π³x² + π²/2) φ`. -/
theorem quasiH0_psi (x : ℝ) :
    -quasiPsiDD x + 4 * π ^ 2 * x ^ 2 * quasiPsi x - 2 * π * quasiPsi x =
      (8 / 3 * π ^ 4 * x ^ 4 - 4 * π ^ 3 * x ^ 2 + π ^ 2 / 2) * oscPhi x := by
  simp only [quasiPsiDD, quasiPsi, quasiQ]
  ring

/-- The identity for `c φ` and `c ψ`; the paper's `ϕ = gauss` is `c = 2^{1/4}`. -/
theorem quasimode_identity_const_mul (c x : ℝ) :
    -(c * quasiPsiDD x) + 4 * π ^ 2 * x ^ 2 * (c * quasiPsi x) - 2 * π * (c * quasiPsi x) =
      c * oscPhiD4 x / 12 + 4 * π ^ 4 / 3 * x ^ 4 * (c * oscPhi x)
        - π ^ 2 / 2 * (c * oscPhi x) := by
  have h := quasimode_identity x
  linear_combination c * h

end BLT

end

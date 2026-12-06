module

public import BLTAudit.Basic
public import BLTAudit.ZakZero

@[expose] public section

/-!
# L2a. Positivity of the corrected approximate ground state (Appendix A.2)

Appendix A.2 of the paper corrects the Gaussian `φ` by `h² ψ` with `ψ = q φ` and
`q (x) = π³x⁴/6 − π²x²/4 + π/32`. This file defines `q` as `quasiQ` and proves:

* `quasiQ_eq_sq`: `quasiQ x = π ((π x² − 3/4)² / 6 − 1/16)` (complete the square in `u = π x²`);
* `quasiQ_ge`: `−π/16 ≤ quasiQ x` for every real `x`, and `quasiQ_eq_min`: equality where
  `π x² = 3/4`, so the bound is sharp;
* `one_add_sq_mul_quasiQ_pos`: `0 < 1 + h² quasiQ x` for `|h| ≤ 1` (as `1 − π/16 > 0`);
* `corrected_state_pos`: `0 < gauss x + h² (quasiQ x * gauss x)` for `|h| ≤ 1`, that is,
  `φ + h² ψ > 0` with `φ = gauss` (the paper's normalised `2^{1/4} e^{−πx²}`), and
  `corrected_state_pos_inv`: the case `h = 1/d` with `1 ≤ d`.

What this file does NOT prove: the quasimode identity `(H₀ − 2π) ψ = −(A + π²/2) φ` (L2c), the
Gaussian moments and `⟨φ, ψ⟩ = 0` (L2b), the residual bound (L3) or anything about the finite
operator `Q_d`. It proves nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

namespace BLT

open Real

/-- The polynomial `q` of Appendix A.2: `q (x) = π³x⁴/6 − π²x²/4 + π/32`. -/
noncomputable def quasiQ (x : ℝ) : ℝ := π ^ 3 * x ^ 4 / 6 - π ^ 2 * x ^ 2 / 4 + π / 32

theorem quasiQ_eq_sq (x : ℝ) :
    quasiQ x = π * ((π * x ^ 2 - 3 / 4) ^ 2 / 6 - 1 / 16) := by
  unfold quasiQ
  ring

theorem quasiQ_ge (x : ℝ) : -(π / 16) ≤ quasiQ x := by
  rw [quasiQ_eq_sq]
  have h2 : 0 ≤ π * ((π * x ^ 2 - 3 / 4) ^ 2 / 6) :=
    mul_nonneg pi_pos.le (by positivity)
  have e : π * ((π * x ^ 2 - 3 / 4) ^ 2 / 6 - 1 / 16)
      = π * ((π * x ^ 2 - 3 / 4) ^ 2 / 6) - π / 16 := by ring
  rw [e]
  linarith

theorem quasiQ_eq_min {x : ℝ} (hx : π * x ^ 2 = 3 / 4) : quasiQ x = -(π / 16) := by
  rw [quasiQ_eq_sq, hx]
  ring

theorem one_add_sq_mul_quasiQ_pos {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    0 < 1 + h ^ 2 * quasiQ x := by
  obtain ⟨h1, h1'⟩ := abs_le.mp hh
  have h2 : h ^ 2 ≤ 1 := by nlinarith
  have h20 : 0 ≤ h ^ 2 := sq_nonneg h
  have h3 : h ^ 2 * (-(π / 16)) ≤ h ^ 2 * quasiQ x :=
    mul_le_mul_of_nonneg_left (quasiQ_ge x) h20
  have h4 : -(π / 16) ≤ h ^ 2 * (-(π / 16)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) pi_pos.le]
  have h5 : π ≤ 4 := pi_le_four
  linarith

theorem corrected_state_pos {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    0 < gauss x + h ^ 2 * (quasiQ x * gauss x) := by
  have e : gauss x + h ^ 2 * (quasiQ x * gauss x) = (1 + h ^ 2 * quasiQ x) * gauss x := by
    ring
  rw [e]
  exact mul_pos (one_add_sq_mul_quasiQ_pos hh x) (gauss_pos x)

theorem corrected_state_pos_inv {d : ℝ} (hd : 1 ≤ d) (x : ℝ) :
    0 < gauss x + (1 / d) ^ 2 * (quasiQ x * gauss x) := by
  have hd0 : 0 < d := by linarith
  have hnn : (0 : ℝ) ≤ 1 / d := div_nonneg zero_le_one hd0.le
  have hle : 1 / d ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hd
      | exact (div_le_one hd0).mpr hd
      | (rw [div_le_iff₀ hd0]; linarith)
  have hh : |1 / d| ≤ 1 := by
    rw [abs_of_nonneg hnn]
    exact hle
  exact corrected_state_pos hh x

end BLT

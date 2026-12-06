module

public import BLTAudit.Basic
public import BLTAudit.PolyGaussChain

@[expose] public section

/-!
# L3e2. Gaussian bounds for polynomial–Gaussians

For a real polynomial `P` let `polyPhi P y = P(y) e^{−πy²}` (L3e1). This file proves:

* `abs_pow_le_factorial_exp`: `|z|^n ≤ (1 + n!) e^{z²}` for every real `z` (from `xⁿ/n! ≤ eˣ`);
* `abs_pow_mul_oscPhi_le`: if `y² ≤ 2 z² + 2` then `|z|^n e^{−πz²} ≤ (1 + n!) e² e^{−y²}` (uses `π ≥ 3`);
* `polyPhi_gauss_bound`: for every `P : Polynomial ℝ` there is `C ≥ 0` with
  `|polyPhi P (y + s)| ≤ C e^{−y²}` for all real `y` and all `|s| ≤ 1`, with the explicit constant
  `C = ∑_{i ≤ deg P} |aᵢ| (1 + i!) e²` (`aᵢ` the coefficients of `P`);
* `polyPhi_abs_le`: the unshifted case `|polyPhi P y| ≤ C e^{−y²}`;
* `polyChain_gauss_bound`: one constant `C ≥ 0` that works for all the derivatives
  `polyPhi (polyChain P k)`, `k ≤ 6`, of L3e1 at once, in the shifted form above.

This is the statement of roadmap item L3e2. The route differs slightly from the hint of the roadmap:
instead of `(1 + |y|)^n e^{−(π/2 − 1) y²}` bounded via a limit, each monomial is bounded by the
exponential series (`Real.pow_div_factorial_le_exp`), and `(y + s − s)² ≤ 2 (y + s)² + 2`.

What this file does NOT prove: the pointwise residual (L3e3), the periodization through `Q_d` (L3e4),
the sampled sums (L3e5) or the residual bound (L3e6). It proves nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

theorem abs_pow_le_factorial_exp (z : ℝ) (n : ℕ) :
    |z| ^ n ≤ (1 + (n.factorial : ℝ)) * Real.exp (z ^ 2) := by
  have h1 : |z| ^ n ≤ 1 + (z ^ 2) ^ n := by
    rcases le_total |z| 1 with h | h
    · have ha : |z| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg z) h
      have hb : 0 ≤ (z ^ 2) ^ n := by positivity
      linarith
    · have ha : |z| ^ n ≤ |z| ^ (2 * n) := pow_le_pow_right₀ h (by omega)
      have e : |z| ^ (2 * n) = (z ^ 2) ^ n := by rw [pow_mul, sq_abs]
      linarith
  have hz : 0 ≤ z ^ 2 := sq_nonneg z
  have h2 : (z ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (z ^ 2) := by
    first
      | exact Real.pow_div_factorial_le_exp _ hz n
      | exact Real.pow_div_factorial_le_exp hz n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h3 : (z ^ 2) ^ n ≤ Real.exp (z ^ 2) * (n.factorial : ℝ) := (div_le_iff₀ hf).mp h2
  have h4 : 1 ≤ Real.exp (z ^ 2) := Real.one_le_exp hz
  have e2 : (1 + (n.factorial : ℝ)) * Real.exp (z ^ 2)
      = Real.exp (z ^ 2) + Real.exp (z ^ 2) * (n.factorial : ℝ) := by ring
  rw [e2]
  linarith

theorem abs_pow_mul_oscPhi_le (n : ℕ) {y z : ℝ} (hyz : y ^ 2 ≤ 2 * z ^ 2 + 2) :
    |z| ^ n * oscPhi z ≤ (1 + (n.factorial : ℝ)) * Real.exp 2 * Real.exp (-y ^ 2) := by
  have h1 := abs_pow_le_factorial_exp z n
  have hpos : 0 ≤ oscPhi z := by unfold oscPhi; positivity
  have h3 : 3 * z ^ 2 ≤ Real.pi * z ^ 2 :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg z)
  have hexp : Real.exp (z ^ 2) * oscPhi z ≤ Real.exp 2 * Real.exp (-y ^ 2) := by
    show Real.exp (z ^ 2) * Real.exp (-Real.pi * z ^ 2) ≤ Real.exp 2 * Real.exp (-y ^ 2)
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [h3, hyz])
  have hc : (0 : ℝ) ≤ 1 + (n.factorial : ℝ) := by positivity
  calc |z| ^ n * oscPhi z ≤ ((1 + (n.factorial : ℝ)) * Real.exp (z ^ 2)) * oscPhi z :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = (1 + (n.factorial : ℝ)) * (Real.exp (z ^ 2) * oscPhi z) := by ring
    _ ≤ (1 + (n.factorial : ℝ)) * (Real.exp 2 * Real.exp (-y ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp hc
    _ = (1 + (n.factorial : ℝ)) * Real.exp 2 * Real.exp (-y ^ 2) := by ring

theorem sq_le_two_mul_add_sq_add_two {y s : ℝ} (hs : |s| ≤ 1) :
    y ^ 2 ≤ 2 * (y + s) ^ 2 + 2 := by
  have h := abs_le.mp hs
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
  nlinarith [sq_nonneg (y + 2 * s)]

theorem polyPhi_gauss_bound (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y s : ℝ, |s| ≤ 1 → |polyPhi P (y + s)| ≤ C * Real.exp (-y ^ 2) := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1),
      |P.coeff i| * ((1 + (i.factorial : ℝ)) * Real.exp 2), ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => by positivity)
  · intro y s hs
    have hyz : y ^ 2 ≤ 2 * (y + s) ^ 2 + 2 := sq_le_two_mul_add_sq_add_two hs
    have hφ : 0 ≤ oscPhi (y + s) := by unfold oscPhi; positivity
    show |P.eval (y + s) * oscPhi (y + s)| ≤ _
    calc |P.eval (y + s) * oscPhi (y + s)|
        = |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (y + s) ^ i * oscPhi (y + s)| := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * (y + s) ^ i * oscPhi (y + s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * ((1 + (i.factorial : ℝ)) * Real.exp 2) * Real.exp (-y ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_mul, abs_of_nonneg hφ, abs_pow]
          have hm := abs_pow_mul_oscPhi_le i hyz
          calc |P.coeff i| * |y + s| ^ i * oscPhi (y + s)
              = |P.coeff i| * (|y + s| ^ i * oscPhi (y + s)) := by ring
            _ ≤ |P.coeff i| * ((1 + (i.factorial : ℝ)) * Real.exp 2 * Real.exp (-y ^ 2)) :=
                mul_le_mul_of_nonneg_left hm (abs_nonneg _)
            _ = |P.coeff i| * ((1 + (i.factorial : ℝ)) * Real.exp 2) * Real.exp (-y ^ 2) := by
                ring
      _ = (∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * ((1 + (i.factorial : ℝ)) * Real.exp 2)) * Real.exp (-y ^ 2) := by
          rw [Finset.sum_mul]

theorem polyPhi_abs_le (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |polyPhi P y| ≤ C * Real.exp (-y ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := polyPhi_gauss_bound P
  refine ⟨C, hC0, fun y => ?_⟩
  have h := hC y 0 (by simp)
  rwa [add_zero] at h

theorem polyChain_gauss_bound (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, k ≤ 6 → ∀ y s : ℝ, |s| ≤ 1 →
      |polyPhi (polyChain P k) (y + s)| ≤ C * Real.exp (-y ^ 2) := by
  choose C hC0 hC using fun k : ℕ => polyPhi_gauss_bound (polyChain P k)
  refine ⟨∑ j ∈ Finset.range 7, C j, Finset.sum_nonneg (fun j _ => hC0 j), ?_⟩
  intro k hk y s hs
  have hle : C k ≤ ∑ j ∈ Finset.range 7, C j :=
    Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_range.mpr (by omega))
  calc |polyPhi (polyChain P k) (y + s)| ≤ C k * Real.exp (-y ^ 2) := hC k y s hs
    _ ≤ (∑ j ∈ Finset.range 7, C j) * Real.exp (-y ^ 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

end BLT

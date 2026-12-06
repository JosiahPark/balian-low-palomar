module

public import BLTAudit.Basic
public import BLTAudit.FiniteZakUnitary
public import BLTAudit.OscillatorResidual

@[expose] public section

/-!
# L6b. The sup bound for the finite Zak transform

For `e : ZMod (d * d) → ℂ` and the finite Zak transform `zak e q r` of `BLTAudit/Basic.lean`
(frequency `q` first, position `r` second), this file proves:

* `norm_zak_sq_le`: `‖zak e q r‖² ≤ ∑_j ‖e j‖²` for every `q r`;
* `norm_zak_le`: `‖zak e q r‖ ≤ √(∑_j ‖e j‖²)`;
* `norm_zak_le_sampledNorm`: `‖zak e q r‖ ≤ √d · sampledNorm d e`, with
  `sampledNorm d e = √(h ∑_j ‖e j‖²)`, `h = 1/d` (L3e6);
* `norm_natCast_mul_zak_le`: `‖(d : ℂ) * zak e q r‖ ≤ d · √d · sampledNorm d e`, the paper's
  `sup |Z_d e| ≤ d ‖e‖_d` in the normalizations of this project (`zak` carries the factor `d^{−1/2}`,
  and `‖·‖_d` is `sampledNorm`, so the paper's bound appears with the extra factor `√d`).

Route: one term of a sum of nonnegative terms is at most the sum, and `parseval_zak` (A3a) gives
`∑_{q,r} ‖zak e q r‖² = ∑_j ‖e j‖²`; this replaces the Cauchy–Schwarz argument of the roadmap item
and gives the same bound.

What this file does NOT prove: the Zak transform of the corrected Gaussian (L6c), [HA] (L6d), and
nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

open Finset

namespace BLT

variable {d : ℕ} [NeZero d]

/-- One value of the finite Zak transform squared is at most the squared norm of the vector. -/
theorem norm_zak_sq_le (e : ZMod (d * d) → ℂ) (q r : ZMod d) :
    ‖zak e q r‖ ^ 2 ≤ ∑ j : ZMod (d * d), ‖e j‖ ^ 2 := by
  rw [← parseval_zak e]
  calc ‖zak e q r‖ ^ 2 ≤ ∑ r' : ZMod d, ‖zak e q r'‖ ^ 2 :=
        Finset.single_le_sum (f := fun r' => ‖zak e q r'‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    _ ≤ ∑ q' : ZMod d, ∑ r' : ZMod d, ‖zak e q' r'‖ ^ 2 :=
        Finset.single_le_sum (f := fun q' => ∑ r' : ZMod d, ‖zak e q' r'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ q)

/-- **L6b.** `‖zak e q r‖ ≤ √(∑_j ‖e j‖²)`. -/
theorem norm_zak_le (e : ZMod (d * d) → ℂ) (q r : ZMod d) :
    ‖zak e q r‖ ≤ Real.sqrt (∑ j : ZMod (d * d), ‖e j‖ ^ 2) := by
  first
  | exact le_trans (le_abs_self _) (Real.abs_le_sqrt (norm_zak_sq_le e q r))
  | exact Real.le_sqrt_of_sq_le (norm_zak_sq_le e q r)
  | exact (Real.le_sqrt (norm_nonneg _)).mpr (norm_zak_sq_le e q r)

/-- `√d · sampledNorm d e = √(∑_j ‖e j‖²)`. -/
theorem sqrt_mul_sampledNorm [NeZero (d * d)] (e : ZMod (d * d) → ℂ) :
    Real.sqrt (d : ℝ) * sampledNorm d e = Real.sqrt (∑ j : ZMod (d * d), ‖e j‖ ^ 2) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold sampledNorm
  rw [← Real.sqrt_mul hd.le]
  congr 1
  rw [← mul_assoc, mul_one_div_cancel hd.ne', one_mul]

/-- **L6b.** `‖zak e q r‖ ≤ √d · sampledNorm d e`. -/
theorem norm_zak_le_sampledNorm [NeZero (d * d)] (e : ZMod (d * d) → ℂ) (q r : ZMod d) :
    ‖zak e q r‖ ≤ Real.sqrt (d : ℝ) * sampledNorm d e := by
  rw [sqrt_mul_sampledNorm]
  exact norm_zak_le e q r

/-- **L6b.** `‖d · zak e q r‖ ≤ d · √d · sampledNorm d e`, the paper's `sup |Z_d e| ≤ d ‖e‖_d` in
these normalizations. -/
theorem norm_natCast_mul_zak_le [NeZero (d * d)] (e : ZMod (d * d) → ℂ) (q r : ZMod d) :
    ‖(d : ℂ) * zak e q r‖ ≤ (d : ℝ) * Real.sqrt (d : ℝ) * sampledNorm d e := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : ‖(d : ℂ)‖ = (d : ℝ) := by
    first
    | exact Complex.norm_natCast d
    | exact RCLike.norm_natCast d
    | simp
  rw [norm_mul, hn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_zak_le_sampledNorm e q r) hd

end BLT

end

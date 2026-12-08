module

public import BLTAudit.Basic
public import BLTAudit.PeriodizationTail
public import BLTAudit.PolyGaussChain
public import BLTAudit.PolyGaussBound
public import BLTAudit.PointwiseResidual
public import BLTAudit.SampledGaussSum
public import BLTAudit.OscillatorResidual
public import BLTAudit.SampledZak

@[expose] public section

/-!
# L6c. The Zak transform of the corrected Gaussian

With `h = 1/d`, the corrected Gaussian `u = quasiU h = oscPhi + h² quasiPsi` (L3e3c), its periodization
`v_d = quasiV d` (L3e6), `x = r.val / d` and `gaussZak` of `Basic`, this file proves (`quasiV_zak_approx`):

  there is `C ≥ 0` such that for every `d ≥ 1` (`[NeZero d]`) and all `q r : ZMod d`,
  `‖√d · zak (quasiV d) q r − 2^{−1/4} · gaussZak (r.val / d) ((−q).val / d)‖ ≤ C h²`,

with `2^{−1/4}` written `(2 ^ (1/4))⁻¹`. Helpers:

* `norm_sampledZakTerm`: `‖sampledZakTerm d f x q m‖ = |f (x + m)|`;
* `sampledZakTerm_quasiU`: the summand for `quasiU h` is the summand for `oscPhi` plus `h²` times the one for `quasiPsi`;
* `sampleWeight_le_two`: `sampleWeight D x ≤ 2`;
* `quasiPsi_shift_tsum_le`: `∑' m, |quasiPsi (x + m)| ≤ B` for `x ∈ [0, 1]`, one `B` (from `polyPhi_abs_le qPoly`, L3e2,
  and `abs_shift_tsum_le`, L3e5, with period `1`).

Route: `zak_periodize` (L6a) for `quasiU h` gives `√d · zak (quasiV d) q r = ∑' m, sampledZakTerm d (quasiU h) x q m`,
`gaussZak_eq_sampledZak` (L6a) gives `2^{−1/4} gaussZak x ((−q).val / d) = ∑' m, sampledZakTerm d oscPhi x q m`, so the
difference is `h² ∑' m, sampledZakTerm d quasiPsi x q m`, of norm at most `h² B`.
Same conventions as L6a: `zak` takes the frequency `q` first; `gaussZak` takes the position first and the frequency `−q`.

What this file does NOT prove: anything about the ground vector `groundC d` or `w_d`, [HA] (`ZakApproxHyp`, L6d), and
nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

open Complex
open scoped Real

namespace BLT

theorem norm_sampledZakTerm (d : ℕ) (f : ℝ → ℝ) (x : ℝ) (q : ℕ) (m : ℤ) :
    ‖sampledZakTerm d f x q m‖ = |f (x + m)| := by
  first
    | (simp only [sampledZakTerm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]; done)
    | simp [sampledZakTerm, Complex.norm_exp_ofReal_mul_I]

theorem sampledZakTerm_quasiU (d : ℕ) (h x : ℝ) (q : ℕ) (m : ℤ) :
    sampledZakTerm d (quasiU h) x q m =
      sampledZakTerm d oscPhi x q m + ((h ^ 2 : ℝ) : ℂ) * sampledZakTerm d quasiPsi x q m := by
  simp only [sampledZakTerm, quasiU]
  push_cast
  ring

theorem sampleWeight_le_two (D x : ℝ) : sampleWeight D x ≤ 2 := by
  have h1 : Real.exp (-x ^ 2) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  have h2 : Real.exp (-(D - x) ^ 2) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (D - x)])
  unfold sampleWeight
  linarith

theorem quasiPsi_shift_tsum_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      Summable (fun m : ℤ => |quasiPsi (x + m)|) ∧ ∑' m : ℤ, |quasiPsi (x + m)| ≤ B := by
  obtain ⟨C₅, hC₅0, hC₅⟩ := polyPhi_abs_le qPoly
  rw [polyPhi_qPoly] at hC₅
  have ht : 0 ≤ tailConst := tailConst_pos.le
  have hE : 0 ≤ C₅ * Real.exp (1 / 4) := mul_nonneg hC₅0 (Real.exp_pos _).le
  refine ⟨C₅ * Real.exp (1 / 4) * 2 * tailConst, mul_nonneg (mul_nonneg hE zero_le_two) ht,
    fun x hx0 hx1 => ?_⟩
  obtain ⟨hs, hle⟩ := abs_shift_tsum_le (d := 1) le_rfl hx0 hx1 hC₅0 hC₅
  simp only [mul_one] at hs hle
  refine ⟨hs, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sampleWeight_le_two 1 x) hE) ht

/-- **L6c.** `‖√d · zak (quasiV d) q r − 2^{−1/4} gaussZak (r.val / d) ((−q).val / d)‖ ≤ C h²` for all `d ≥ 1`. -/
theorem quasiV_zak_approx :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (q r : ZMod d),
      ‖((Real.sqrt d : ℝ) : ℂ) * zak (quasiV d) q r -
          ((((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ : ℝ) : ℂ) * gaussZak ((r.val : ℝ) / d) (((-q).val : ℝ) / d)‖
        ≤ C * (1 / (d : ℝ)) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := quasiPsi_shift_tsum_le
  obtain ⟨A, hA0, hA⟩ := quasiU_gauss_bound
  refine ⟨B, hB0, ?_⟩
  intro d _ q r
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hx0 : 0 ≤ (r.val : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hdpos.le
  have hx1 : (r.val : ℝ) / d ≤ 1 :=
    (div_le_iff₀ hdpos).mpr (by rw [one_mul]; exact_mod_cast (ZMod.val_lt r).le)
  have hh0 : 0 ≤ 1 / (d : ℝ) := div_nonneg zero_le_one hdpos.le
  have hh1 : 1 / (d : ℝ) ≤ 1 :=
    (div_le_iff₀ hdpos).mpr (by rw [one_mul]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  -- summability of the three sampled series
  have hsU : Summable (fun m : ℤ => quasiU (1 / (d : ℝ)) ((r.val : ℝ) / d + m)) :=
    (summable_shift_of_gauss le_rfl hA0 (fun y => hA (1 / (d : ℝ)) y hh0 hh1) ((r.val : ℝ) / d)).congr
      fun k => by simp only [mul_one]
  have hgφ : ∀ y, |oscPhi y| ≤ 1 * Real.exp (-y ^ 2) := fun y => by
    unfold oscPhi
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ π - 1) (sq_nonneg y)])
  have hsφ : Summable (fun m : ℤ => oscPhi ((r.val : ℝ) / d + m)) :=
    (summable_shift_of_gauss le_rfl zero_le_one hgφ ((r.val : ℝ) / d)).congr fun k => by
      simp only [mul_one]
  have hsabs := (hB _ hx0 hx1).1
  have hsψ : Summable (fun m : ℤ => quasiPsi ((r.val : ℝ) / d + m)) := by
    first
      | exact summable_abs_iff.mp hsabs
      | exact hsabs.of_abs
      | exact Summable.of_norm hsabs
  have hTφ := summable_sampledZakTerm (d := d) oscPhi ((r.val : ℝ) / d) q.val hsφ
  have hTψ := summable_sampledZakTerm (d := d) quasiPsi ((r.val : ℝ) / d) q.val hsψ
  -- the three identities
  have hsq : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    exact_mod_cast this.ne'
  have e1 : ((Real.sqrt d : ℝ) : ℂ) * zak (quasiV d) q r =
      ∑' m : ℤ, sampledZakTerm d (quasiU (1 / (d : ℝ))) ((r.val : ℝ) / d) q.val m := by
    rw [show zak (quasiV d) q r =
        zak (fun j => ((periodize d (quasiU (1 / (d : ℝ))) j : ℝ) : ℂ)) q r from rfl,
      zak_periodize (quasiU (1 / (d : ℝ))) q r hsU, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hc : ((((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ h2ne, Complex.ofReal_one]
  have e2 : ((((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ : ℝ) : ℂ) * gaussZak ((r.val : ℝ) / d) (((-q).val : ℝ) / d) =
      ∑' m : ℤ, sampledZakTerm d oscPhi ((r.val : ℝ) / d) q.val m := by
    rw [gaussZak_eq_sampledZak (d := d) ((r.val : ℝ) / d) q, ← mul_assoc, hc, one_mul]
  have e3 : ∑' m : ℤ, sampledZakTerm d (quasiU (1 / (d : ℝ))) ((r.val : ℝ) / d) q.val m =
      ∑' m : ℤ, sampledZakTerm d oscPhi ((r.val : ℝ) / d) q.val m +
        (((1 / (d : ℝ)) ^ 2 : ℝ) : ℂ) * ∑' m : ℤ, sampledZakTerm d quasiPsi ((r.val : ℝ) / d) q.val m := by
    have H := (hTφ.hasSum.add (hTψ.hasSum.mul_left ((((1 / (d : ℝ)) ^ 2 : ℝ) : ℂ)))).tsum_eq
    rw [← H]
    exact tsum_congr fun m => sampledZakTerm_quasiU d _ _ _ m
  -- the bound on the correction series
  have hnorm : ‖∑' m : ℤ, sampledZakTerm d quasiPsi ((r.val : ℝ) / d) q.val m‖ ≤ B := by
    have hS : Summable (fun m : ℤ => ‖sampledZakTerm d quasiPsi ((r.val : ℝ) / d) q.val m‖) := by
      simp only [norm_sampledZakTerm]
      exact hsabs
    calc _ ≤ ∑' m : ℤ, ‖sampledZakTerm d quasiPsi ((r.val : ℝ) / d) q.val m‖ := norm_tsum_le_tsum_norm hS
      _ = ∑' m : ℤ, |quasiPsi ((r.val : ℝ) / d + m)| := by simp only [norm_sampledZakTerm]
      _ ≤ B := (hB _ hx0 hx1).2
  have key : ((Real.sqrt d : ℝ) : ℂ) * zak (quasiV d) q r -
      ((((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ : ℝ) : ℂ) * gaussZak ((r.val : ℝ) / d) (((-q).val : ℝ) / d) =
      (((1 / (d : ℝ)) ^ 2 : ℝ) : ℂ) * ∑' m : ℤ, sampledZakTerm d quasiPsi ((r.val : ℝ) / d) q.val m := by
    rw [e1, e2, e3]
    ring
  have hn : ‖((((1 / (d : ℝ)) ^ 2 : ℝ)) : ℂ)‖ = (1 / (d : ℝ)) ^ 2 := by
    first
      | rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      | rw [Complex.norm_of_nonneg (sq_nonneg _)]
      | simp
  rw [key, norm_mul, hn]
  calc _ ≤ (1 / (d : ℝ)) ^ 2 * B := mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = B * (1 / (d : ℝ)) ^ 2 := mul_comm _ _

end BLT

end

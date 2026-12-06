module

public import BLTAudit.Basic
public import BLTAudit.PeriodizationTail
public import BLTAudit.FiniteZakModulation
public import BLTAudit.FiniteZakUnitary
public import BLTAudit.OscillatorGaussian
public import BLTAudit.OscillatorResidual

@[expose] public section

/-!
# L6a. The sampled Zak identity (A8)

For `f : ℝ → ℝ`, `x = r.val / d` and `q r : ZMod d`, write
`sampledZakTerm d f x q.val m = f (x + m) e^{2πi m q.val / d}` (`m : ℤ`). Proved here:

* `zakSplit_injective`, `zakSplit_surjective`: `(b, k) ↦ b.val + k d` is a bijection `ZMod d × ℤ ≃ ℤ`;
  `tsum_zakSplit`: `∑_b ∑'_k g (b.val + k d) = ∑'_m g m` for summable `g : ℤ → ℂ`;
* `summable_sampledZakTerm`: the series is summable when `m ↦ f (x + m)` is (over `ℤ`);
* `zak_periodize` (A8): if `m ↦ f (r.val / d + m)` is summable, then
  `zak (S_d f) q r = (√d)⁻¹ ∑'_m f (r.val / d + m) e^{2πi m q.val / d}`, with `S_d f = periodize d f`
  (L3d). Route: the index `b d + r` has `x_j = r.val / d + b.val`, the character is
  `e^{2πi q.val b.val / d}`, and `m = b.val + k d` reindexes the double series;
* `gaussZak_eq_sampledZak`: `2^{1/4} ∑'_m oscPhi (x + m) e^{2πi m q.val / d} = gaussZak x ((−q).val / d)`
  (substitute `m = −r` in `gaussZak`; `gauss = 2^{1/4} oscPhi`; `(−q).val + q.val ≡ 0 mod d`);
* `zak_periodize_oscPhi`: `2^{1/4} √d · zak (S_d oscPhi) q r = gaussZak (r.val / d) ((−q).val / d)`.

Convention, against the paper's `Z_d S_d f (m, n) = Z f (m/d, n/d)`: here the first argument of `zak`
is the frequency `q` and the second the position `r`; `gaussZak x y = ∑_r φ(x − r) e^{2πiry}` takes
position first, and the frequency enters with the sign `−q` (as in H10: `d · zak g_d q r` against
`F (r/d, (−q)/d)`); the factor `d^{−1/2}` of `zak` is kept explicit and `2^{1/4}` comes from
`gauss = 2^{1/4} oscPhi`.

What this file does NOT prove: the sup bound for `zak` (L6b), the Zak transform of the corrected
Gaussian `quasiU` (L6c), [HA] (L6d); nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

open Complex
open scoped Real

namespace BLT

variable {d : ℕ} [NeZero d]

/-- The summand `f (x + m) e^{2πi m q / d}` of the sampled Zak series. -/
def sampledZakTerm (d : ℕ) (f : ℝ → ℝ) (x : ℝ) (q : ℕ) (m : ℤ) : ℂ :=
  (f (x + m) : ℂ) * Complex.exp (((2 * π * m * q / d : ℝ) : ℂ) * I)

/-- The index map `(b, k) ↦ b.val + k d`. -/
def zakSplit (d : ℕ) (p : ZMod d × ℤ) : ℤ := (p.1.val : ℤ) + p.2 * d

theorem zakSplit_injective : Function.Injective (zakSplit d) := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  simp only [zakSplit] at h
  have hd : (0 : ℤ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hb : (b.val : ℤ) < d := by exact_mod_cast ZMod.val_lt b
  have hb' : (b'.val : ℤ) < d := by exact_mod_cast ZMod.val_lt b'
  have h1 : ((b.val : ℤ) + k * d) % d = b.val := by
    rw [Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by positivity) hb
  have h2 : ((b'.val : ℤ) + k' * d) % d = b'.val := by
    rw [Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by positivity) hb'
  have hv : (b.val : ℤ) = b'.val := by rw [← h1, ← h2, h]
  have hk : k * (d : ℤ) = k' * d := by linarith
  have hk' : k = k' := mul_right_cancel₀ hd.ne' hk
  have hbb : b = b' := ZMod.val_injective d (by exact_mod_cast hv)
  rw [hbb, hk']

theorem zakSplit_surjective : Function.Surjective (zakSplit d) := by
  intro m
  have hd' : (0 : ℤ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h0 : 0 ≤ m % d := Int.emod_nonneg m hd'.ne'
  have hlt : m % d < d := Int.emod_lt_of_pos m hd'
  have h1 := Int.toNat_of_nonneg h0
  have hn : (m % d).toNat < d := by
    have h2 : (((m % d).toNat : ℕ) : ℤ) < d := by rw [h1]; exact hlt
    exact_mod_cast h2
  refine ⟨((((m % d).toNat : ℕ) : ZMod d), m / d), ?_⟩
  simp only [zakSplit]
  rw [ZMod.val_cast_of_lt hn, h1]
  exact Int.emod_add_ediv_mul m d

theorem tsum_zakSplit {g : ℤ → ℂ} (hg : Summable g) :
    ∑ b : ZMod d, ∑' k : ℤ, g ((b.val : ℤ) + k * d) = ∑' m : ℤ, g m := by
  let e : ZMod d × ℤ ≃ ℤ :=
    Equiv.ofBijective (zakSplit d) ⟨zakSplit_injective, zakSplit_surjective⟩
  have hG : Summable (fun p : ZMod d × ℤ => g (e p)) := e.summable_iff.mpr hg
  calc ∑ b : ZMod d, ∑' k : ℤ, g ((b.val : ℤ) + k * d)
      = ∑' b : ZMod d, ∑' k : ℤ, g (e (b, k)) := (tsum_fintype _).symm
    _ = ∑' p : ZMod d × ℤ, g (e p) := hG.tsum_prod.symm
    _ = ∑' m : ℤ, g m := e.tsum_eq g

theorem summable_sampledZakTerm (f : ℝ → ℝ) (x : ℝ) (q : ℕ)
    (hf : Summable (fun m : ℤ => f (x + m))) : Summable (sampledZakTerm d f x q) := by
  refine Summable.of_norm_bounded hf.abs fun m => ?_
  have h1 : ‖sampledZakTerm d f x q m‖ = |f (x + m)| := by
    first
      | (simp only [sampledZakTerm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]; done)
      | simp [sampledZakTerm, Complex.norm_exp_ofReal_mul_I]
  exact h1.le

/-- One block `b` of the Zak sum: the character times the periodization is the subseries
`m = b.val + k d`. -/
theorem zak_periodize_block (f : ℝ → ℝ) (q r b : ZMod d) :
    ZMod.stdAddChar (q * b) * ((periodize d f ((b.val * d + r.val : ℕ) : ZMod (d * d)) : ℝ) : ℂ) =
      ∑' k : ℤ, sampledZakTerm d f ((r.val : ℝ) / d) q.val ((b.val : ℤ) + k * d) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hval : (((b.val * d + r.val : ℕ) : ZMod (d * d))).val = b.val * d + r.val :=
    ZMod.val_cast_of_lt (zakIndex_lt b r)
  have hchar : ZMod.stdAddChar (q * b) =
      Complex.exp (((2 * π * (b.val : ℝ) * (q.val : ℝ) / d : ℝ) : ℂ) * I) := by
    have h1 : q * b = ((q.val * b.val : ℕ) : ZMod d) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h1, stdAddChar_natCast]
    congr 1
    push_cast
    ring
  unfold periodize
  rw [hval, hchar, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hx : ((b.val * d + r.val : ℕ) : ℝ) / d + (k : ℝ) * d =
      (r.val : ℝ) / d + (((b.val : ℤ) + k * d : ℤ) : ℝ) := by
    first | (push_cast; field_simp; ring) | (push_cast; field_simp) | (push_cast; ring)
  have harg : (((2 * π * (((b.val : ℤ) + k * d : ℤ) : ℝ) * (q.val : ℝ) / d : ℝ) : ℂ) * I) =
      ((2 * π * (b.val : ℝ) * (q.val : ℝ) / d : ℝ) : ℂ) * I + ((k * q.val : ℤ) : ℂ) * (2 * π * I) := by
    first | (push_cast; field_simp; ring) | (push_cast; field_simp) | (push_cast; ring)
  simp only [sampledZakTerm]
  rw [hx, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ring

/-- **L6a (A8).** The finite Zak transform of a periodization is the sampled Zak series. -/
theorem zak_periodize (f : ℝ → ℝ) (q r : ZMod d)
    (hf : Summable (fun m : ℤ => f ((r.val : ℝ) / d + m))) :
    zak (fun j => (periodize d f j : ℂ)) q r =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ∑' m : ℤ, sampledZakTerm d f ((r.val : ℝ) / d) q.val m := by
  simp only [zak]
  congr 1
  rw [← tsum_zakSplit (d := d) (summable_sampledZakTerm (d := d) f _ q.val hf)]
  exact Finset.sum_congr rfl fun b _ => zak_periodize_block f q r b

/-- For `f = oscPhi` the sampled series is `2^{−1/4} gaussZak x ((−q).val / d)`. -/
theorem gaussZak_eq_sampledZak (x : ℝ) (q : ZMod d) :
    gaussZak x (((-q).val : ℝ) / d) =
      (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * ∑' m : ℤ, sampledZakTerm d oscPhi x q.val m := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  obtain ⟨t, ht⟩ : d ∣ (-q).val + q.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      neg_add_cancel]
  have hq : (q.val : ℝ) = d * t - (-q).val := by
    have : ((-q).val : ℝ) + q.val = d * t := by exact_mod_cast ht
    linarith
  have hneg := (Equiv.neg ℤ).tsum_eq (fun r : ℤ => ((gauss (x - (r : ℝ)) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((((-q).val : ℝ) / d : ℝ) : ℂ)))
  simp only [Equiv.neg_apply] at hneg
  unfold gaussZak
  rw [← hneg, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have harg : ((2 * π * (m : ℝ) * (q.val : ℝ) / d : ℝ) : ℂ) * I =
      2 * π * I * ((-m : ℤ) : ℂ) * ((((-q).val : ℝ) / d : ℝ) : ℂ) + ((m * t : ℤ) : ℂ) * (2 * π * I) := by
    rw [hq]
    first | (push_cast; field_simp; ring) | (push_cast; field_simp) | (push_cast; ring)
  have hx : x - ((-m : ℤ) : ℝ) = x + m := by rw [Int.cast_neg, sub_neg_eq_add]
  simp only [sampledZakTerm, gauss, oscPhi]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hx, Complex.ofReal_mul]
  ring

/-- **L6a for the Gaussian.** `2^{1/4} √d · zak (S_d oscPhi) q r = gaussZak (r.val / d) ((−q).val / d)`. -/
theorem zak_periodize_oscPhi (q r : ZMod d) :
    (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        (((Real.sqrt d : ℝ) : ℂ) * zak (fun j => (periodize d oscPhi j : ℂ)) q r) =
      gaussZak ((r.val : ℝ) / d) (((-q).val : ℝ) / d) := by
  have hg : ∀ y, |oscPhi y| ≤ 1 * Real.exp (-y ^ 2) := fun y => by
    unfold oscPhi
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ π - 1) (sq_nonneg y)])
  have hs : Summable (fun m : ℤ => oscPhi ((r.val : ℝ) / d + m)) :=
    (summable_shift_of_gauss le_rfl zero_le_one hg ((r.val : ℝ) / d)).congr fun k => by
      simp only [mul_one]
  have hsq : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
    exact_mod_cast this.ne'
  rw [zak_periodize oscPhi q r hs, gaussZak_eq_sampledZak (d := d) ((r.val : ℝ) / d) q, ← mul_assoc ((Real.sqrt d : ℝ) : ℂ),
    mul_inv_cancel₀ hsq, one_mul]

end BLT

end

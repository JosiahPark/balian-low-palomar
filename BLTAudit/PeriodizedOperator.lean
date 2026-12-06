module

public import BLTAudit.Basic
public import BLTAudit.OscillatorOperator
public import BLTAudit.PeriodizationTail

@[expose] public section

/-!
# L3e4. The periodization through `Q_d`

For `f : ℝ → ℝ` let `perOp d f y = d² (2 f y − f (y − h) − f (y + h)) + 4 d² sin² (π y / d) f y` (`h = 1/d`), the
continuum counterpart of `Q_d` (L3a). For `j : ZMod (d * d)` write `x_j = j.val / d`. This file proves, for `1 ≤ d` and
`f` with `∀ x, Summable (fun k : ℤ => f (x + k d))`:

* `oscQ_periodize`: `oscQ d (fun j => (periodize d f j : ℂ)) j = ((∑' k : ℤ, perOp d f (x_j + k d) : ℝ) : ℂ)`,
  from its real form `periodize_perOp`;
* on the way: `periodize_add_one`, `periodize_sub_one` (the neighbours `j ± 1` sit at `x_j ± h` up to a whole number of
  periods, `val_add_one_div`, `val_sub_one_div`, including the wraparound in `ZMod (d * d)`), `tsum_shift_int` (a shift
  by `m d` does not change `∑_k f (x + k d)`), `sin_sq_shift` (`sin² (π y / d)` is `d`-periodic) and `tsum_perOp`.

What this file does NOT prove: any bound on `perOp d f`, the pointwise residual (L3e3) or the residual bound (L3e6);
nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- `perOp d f y = d² (2 f y − f (y − 1/d) − f (y + 1/d)) + 4 d² sin² (π y / d) f y`. -/
def perOp (d : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (d : ℝ) ^ 2 * (2 * f y - f (y - 1 / d) - f (y + 1 / d)) +
    4 * (d : ℝ) ^ 2 * Real.sin (π * y / d) ^ 2 * f y

/-- Shifting the summation index by `m` does not change `∑_k f (x + k D)`. -/
theorem tsum_shift_int (f : ℝ → ℝ) (x D : ℝ) (m : ℤ) :
    ∑' k : ℤ, f (x + m * D + k * D) = ∑' k : ℤ, f (x + k * D) := by
  calc ∑' k : ℤ, f (x + m * D + k * D)
      = ∑' k : ℤ, f (x + ((Equiv.addRight m k : ℤ) : ℝ) * D) := by
        refine tsum_congr (fun k => ?_)
        show f (x + m * D + k * D) = f (x + ((k + m : ℤ) : ℝ) * D)
        push_cast
        first
          | (congr 1; ring)
          | ring_nf
    _ = ∑' k : ℤ, f (x + k * D) := Equiv.tsum_eq (Equiv.addRight m) (fun k : ℤ => f (x + k * D))

/-- `(a mod d²) / d = a / d − ⌊a / d²⌋ d`. -/
theorem mod_div_eq (d a : ℕ) (hd : 0 < d) :
    ((a % (d * d) : ℕ) : ℝ) / d = (a : ℝ) / d - ((a / (d * d) : ℕ) : ℝ) * d := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h := Nat.mod_add_div a (d * d)
  have hR : ((a % (d * d) : ℕ) : ℝ) = (a : ℝ) - (d : ℝ) * d * ((a / (d * d) : ℕ) : ℝ) := by
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_add, Nat.cast_mul] at h'
    linarith
  rw [hR]
  first
    | (field_simp; ring)
    | field_simp

/-- `sin² (π y / D)` is `D`-periodic. -/
theorem sin_sq_shift {D : ℝ} (hD : D ≠ 0) (x : ℝ) (k : ℤ) :
    Real.sin (π * (x + k * D) / D) ^ 2 = Real.sin (π * x / D) ^ 2 := by
  have e : 2 * (π * (x + k * D) / D) = 2 * (π * x / D) + k * (2 * π) := by
    first
      | (field_simp; ring)
      | field_simp
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub, e, Real.cos_add_int_mul_two_pi]

/-- The sum of `perOp d f` over the translates `x + k d`. -/
theorem tsum_perOp {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) (hs : ∀ x : ℝ, Summable (fun k : ℤ => f (x + k * d)))
    (x : ℝ) :
    ∑' k : ℤ, perOp d f (x + k * d) =
      (d : ℝ) ^ 2 * (2 * ∑' k : ℤ, f (x + k * d) - ∑' k : ℤ, f (x - 1 / d + k * d)
          - ∑' k : ℤ, f (x + 1 / d + k * d)) +
        4 * (d : ℝ) ^ 2 * Real.sin (π * x / d) ^ 2 * ∑' k : ℤ, f (x + k * d) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hterm : ∀ k : ℤ, perOp d f (x + k * d) =
      (d : ℝ) ^ 2 * (2 * f (x + k * d) - f (x - 1 / d + k * d) - f (x + 1 / d + k * d)) +
        4 * (d : ℝ) ^ 2 * Real.sin (π * x / d) ^ 2 * f (x + k * d) := by
    intro k
    unfold perOp
    rw [sin_sq_shift hd' x k, show x + k * d - 1 / d = x - 1 / d + k * d by ring,
      show x + k * d + 1 / d = x + 1 / d + k * d by ring]
  have H := (((((hs x).hasSum.mul_left 2).sub (hs (x - 1 / d)).hasSum).sub
    (hs (x + 1 / d)).hasSum).mul_left ((d : ℝ) ^ 2)).add
    ((hs x).hasSum.mul_left (4 * (d : ℝ) ^ 2 * Real.sin (π * x / d) ^ 2))
  rw [tsum_congr hterm]
  exact H.tsum_eq

variable {d : ℕ} [NeZero (d * d)]

theorem val_add_one_div (hd : 0 < d) (j : ZMod (d * d)) :
    ∃ m : ℤ, (((j + 1).val : ℝ) / d) = (j.val : ℝ) / d + 1 / d + m * d := by
  have h1 : j + 1 = ((j.val + 1 : ℕ) : ZMod (d * d)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have h2 : (j + 1).val = (j.val + 1) % (d * d) := by
    rw [h1, ZMod.val_natCast]
  refine ⟨-(((j.val + 1) / (d * d) : ℕ) : ℤ), ?_⟩
  rw [h2, mod_div_eq d _ hd]
  generalize (j.val + 1) / (d * d) = q
  push_cast
  ring

theorem val_sub_one_div (hd : 0 < d) (j : ZMod (d * d)) :
    ∃ m : ℤ, (((j - 1).val : ℝ) / d) = (j.val : ℝ) / d - 1 / d + m * d := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdd : 1 ≤ d * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' hd.ne')
  have h1 : j - 1 = ((j.val + (d * d - 1) : ℕ) : ZMod (d * d)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub hdd, ZMod.natCast_self, Nat.cast_one]
    ring
  have h2 : (j - 1).val = (j.val + (d * d - 1)) % (d * d) := by
    rw [h1, ZMod.val_natCast]
  refine ⟨1 - (((j.val + (d * d - 1)) / (d * d) : ℕ) : ℤ), ?_⟩
  rw [h2, mod_div_eq d _ hd]
  generalize (j.val + (d * d - 1)) / (d * d) = q
  rw [Nat.cast_add, Nat.cast_sub hdd]
  push_cast
  first
    | (field_simp; ring)
    | field_simp

theorem periodize_add_one (hd : 0 < d) (f : ℝ → ℝ) (j : ZMod (d * d)) :
    periodize d f (j + 1) = ∑' k : ℤ, f ((j.val : ℝ) / d + 1 / d + k * d) := by
  obtain ⟨m, hm⟩ := val_add_one_div hd j
  unfold periodize
  rw [hm]
  exact tsum_shift_int f _ _ m

theorem periodize_sub_one (hd : 0 < d) (f : ℝ → ℝ) (j : ZMod (d * d)) :
    periodize d f (j - 1) = ∑' k : ℤ, f ((j.val : ℝ) / d - 1 / d + k * d) := by
  obtain ⟨m, hm⟩ := val_sub_one_div hd j
  unfold periodize
  rw [hm]
  exact tsum_shift_int f _ _ m

/-- **L3e4**, real form: the pointwise formula of `Q_d` (L3a) applied to `periodize d f`. -/
theorem periodize_perOp (hd : 1 ≤ d) (f : ℝ → ℝ)
    (hs : ∀ x : ℝ, Summable (fun k : ℤ => f (x + k * d))) (j : ZMod (d * d)) :
    (d : ℝ) ^ 2 * (2 * periodize d f j - periodize d f (j - 1) - periodize d f (j + 1)) +
      4 * (d : ℝ) ^ 2 * Real.sin (π * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 * periodize d f j =
    ∑' k : ℤ, perOp d f ((j.val : ℝ) / d + k * d) := by
  have hd0 : 0 < d := hd
  rw [tsum_perOp hd0 f hs, periodize_add_one hd0, periodize_sub_one hd0,
    show π * (j.val : ℝ) / (d : ℝ) ^ 2 = π * ((j.val : ℝ) / d) / d by ring]
  rfl

/-- **L3e4.** `Q_d` applied to the periodization is the periodization of `perOp d f`. -/
theorem oscQ_periodize (hd : 1 ≤ d) (f : ℝ → ℝ)
    (hs : ∀ x : ℝ, Summable (fun k : ℤ => f (x + k * d))) (j : ZMod (d * d)) :
    oscQ d (fun i => ((periodize d f i : ℝ) : ℂ)) j =
      ((∑' k : ℤ, perOp d f ((j.val : ℝ) / d + k * d) : ℝ) : ℂ) := by
  rw [oscQ_apply, ← periodize_perOp hd f hs j]
  push_cast
  ring

end BLT

end

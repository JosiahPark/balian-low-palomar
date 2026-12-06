module

public import BLTAudit.Basic
public import BLTAudit.OscillatorGaussian
public import BLTAudit.PeriodizationTail
public import BLTAudit.PeriodizedOperator

@[expose] public section

/-!
# L4d1. Parity of periodizations

For `j : ZMod (d * d)` write `x_j = j.val / d`. This file proves:

* `val_neg_div`: `x_{−j} = −x_j + m d` for some `m : ℤ` (also at `j = 0`);
* `periodize_neg`: `periodize d f (−j) = periodize d (fun y => f (−y)) j` for every `f : ℝ → ℝ` (no summability is needed:
  a shift of the summation index and `k ↦ −k` are bijections of `ℤ`);
* `sum_periodize_even_odd`: for even `f` and odd `g`, `∑_j periodize d f j · periodize d g j = 0`;
* `oscPhi_neg`, `oscPsi_neg` and `sum_periodize_oscPhi_oscPsi`: `∑_j S_d φ (j) · S_d (xφ) (j) = 0` for `φ = oscPhi`,
  `xφ = oscPsi` (D1), so `⟨S_d φ, S_d (xφ)⟩_d = 0` exactly.

What this file does NOT prove: lower bounds for the sampled norms (L4d2), the sampled form (L4d3) or anything about eigenvalues;
nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

variable {d : ℕ} [NeZero (d * d)]

theorem val_neg_div (hd : 0 < d) (j : ZMod (d * d)) :
    ∃ m : ℤ, (((-j).val : ℝ) / d) = -((j.val : ℝ) / d) + m * d := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hjle : j.val ≤ d * d := (ZMod.val_lt j).le
  have h1 : -j = ((d * d - j.val : ℕ) : ZMod (d * d)) := by
    rw [Nat.cast_sub hjle, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  have h2 : (-j).val = (d * d - j.val) % (d * d) := by
    rw [h1, ZMod.val_natCast]
  refine ⟨1 - (((d * d - j.val) / (d * d) : ℕ) : ℤ), ?_⟩
  rw [h2, mod_div_eq d _ hd]
  generalize (d * d - j.val) / (d * d) = q
  rw [Nat.cast_sub hjle]
  push_cast
  first
    | (field_simp; ring)
    | field_simp

/-- `S_d f (−j) = S_d (f ∘ neg) (j)`. -/
theorem periodize_neg (hd : 0 < d) (f : ℝ → ℝ) (j : ZMod (d * d)) :
    periodize d f (-j) = periodize d (fun y => f (-y)) j := by
  obtain ⟨m, hm⟩ := val_neg_div hd j
  unfold periodize
  rw [hm]
  calc ∑' k : ℤ, f (-((j.val : ℝ) / d) + m * d + k * d)
      = ∑' k : ℤ, f (-((j.val : ℝ) / d) + k * d) := tsum_shift_int f _ _ m
    _ = ∑' k : ℤ, f (-((j.val : ℝ) / d) + ((Equiv.neg ℤ k : ℤ) : ℝ) * d) :=
        (Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ => f (-((j.val : ℝ) / d) + (k : ℝ) * d))).symm
    _ = ∑' k : ℤ, f (-((j.val : ℝ) / d + k * d)) := by
        refine tsum_congr (fun k => ?_)
        show f (-((j.val : ℝ) / d) + ((-k : ℤ) : ℝ) * d) = f (-((j.val : ℝ) / d + k * d))
        congr 1
        push_cast
        ring

/-- For even `f` and odd `g`, the sampled products of their periodizations add up to zero. -/
theorem sum_periodize_even_odd (hd : 0 < d) {f g : ℝ → ℝ} (hf : ∀ y, f (-y) = f y)
    (hg : ∀ y, g (-y) = -g y) :
    ∑ j : ZMod (d * d), periodize d f j * periodize d g j = 0 := by
  have hfe : (fun y => f (-y)) = f := funext hf
  have hge : (fun y => g (-y)) = fun y => -g y := funext hg
  have hpos : ∀ j : ZMod (d * d), periodize d f (-j) = periodize d f j := by
    intro j
    rw [periodize_neg hd, hfe]
  have hneg : ∀ j : ZMod (d * d), periodize d g (-j) = -periodize d g j := by
    intro j
    rw [periodize_neg hd, hge]
    unfold periodize
    simp only [tsum_neg]
  have hS : ∑ j : ZMod (d * d), periodize d f j * periodize d g j =
      ∑ j : ZMod (d * d), periodize d f (-j) * periodize d g (-j) :=
    (Fintype.sum_equiv (Equiv.neg (ZMod (d * d)))
      (fun j => periodize d f (-j) * periodize d g (-j))
      (fun j => periodize d f j * periodize d g j) (fun j => rfl)).symm
  simp only [hpos, hneg, mul_neg, Finset.sum_neg_distrib] at hS
  linarith

theorem oscPhi_neg (y : ℝ) : oscPhi (-y) = oscPhi y := by
  unfold oscPhi
  rw [neg_sq]

theorem oscPsi_neg (y : ℝ) : oscPsi (-y) = -oscPsi y := by
  unfold oscPsi
  rw [oscPhi_neg]
  ring

/-- `⟨S_d φ, S_d (xφ)⟩_d = 0`: the sampled periodizations of `φ` and `xφ` are orthogonal. -/
theorem sum_periodize_oscPhi_oscPsi (hd : 0 < d) :
    ∑ j : ZMod (d * d), periodize d oscPhi j * periodize d oscPsi j = 0 :=
  sum_periodize_even_odd hd oscPhi_neg oscPsi_neg

end BLT

end

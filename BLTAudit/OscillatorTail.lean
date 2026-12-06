module

public import BLTAudit.Basic
public import BLTAudit.OscillatorOperator

@[expose] public section

/-!
# L4a. The form of `Q_d` and its tail bound

With `h = 1/d`, `x_j = j.val / d` for `j : ZMod (d * d)` and `ρ (x) = min x (d − x)` (the distance of `x ∈ [0, d]` to
`dℤ`), this file defines the sampled form

  `oscForm d b = h ∑_j (d² ‖b j − b (j + 1)‖² + 4 d² sin² (π j.val / d²) ‖b j‖²)`

and proves:

* `oscForm_eq_re_ip`: `oscForm d b = h · Re ⟨b, Q_d b⟩` (from `re_ip_oscQ_eq_sum` of L3a);
* `potential_ge_sq`: `16 ρ (x)² ≤ 4 D² sin² (π x / D)` for `0 ≤ x ≤ D` (`Real.mul_le_sin`, `sin t ≥ 2t/π` on `[0, π/2]`),
  and at the nodes `node_potential_ge`: `16 ρ (x_j)² ≤ 4 d² sin² (π j.val / d²)`, the bound `V_d (x_j) ≥ 16 x_j²` of A.1;
* `kinetic_le_oscForm`: `h ∑_j d² ‖b j − b (j + 1)‖² ≤ oscForm d b` (the paper's `K_d ≤ q_d (b)`);
* `moment_le_oscForm`: `h ∑_j ρ (x_j)² ‖b j‖² ≤ oscForm d b / 16`, the finite part of (A2).

What this file does NOT prove: the interpolation identities (A1) (L4b), the integral form of (A2) for the step function,
compactness (L4g) or anything about eigenvalues; nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real Finset

/-- `16 ρ (x)² ≤ 4 D² sin² (π x / D)` for `0 ≤ x ≤ D`, with `ρ (x) = min x (D − x)`. -/
theorem potential_ge_sq {D x : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    16 * (min x (D - x)) ^ 2 ≤ 4 * D ^ 2 * Real.sin (π * x / D) ^ 2 := by
  have hD' : D ≠ 0 := hD.ne'
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  have hρ0 : 0 ≤ min x (D - x) := le_min hx0 (by linarith)
  have hρ2 : min x (D - x) ≤ D / 2 := by
    rcases le_total x (D - x) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hsin : Real.sin (π * x / D) ^ 2 = Real.sin (π * min x (D - x) / D) ^ 2 := by
    rcases le_total x (D - x) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have e : π * (D - x) / D = π - π * x / D := by
        first
          | (field_simp; ring)
          | field_simp
      rw [e, Real.sin_pi_sub]
  have ht0 : 0 ≤ π * min x (D - x) / D := div_nonneg (mul_nonneg Real.pi_pos.le hρ0) hD.le
  have ht1 : π * min x (D - x) / D ≤ π / 2 := by
    rw [div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left hρ2 Real.pi_pos.le]
  have hs := Real.mul_le_sin ht0 ht1
  have e : 2 / π * (π * min x (D - x) / D) = 2 * min x (D - x) / D := by
    first
      | (field_simp; ring)
      | field_simp
  rw [e] at hs
  have h2 : 0 ≤ 2 * min x (D - x) / D := div_nonneg (mul_nonneg (by norm_num) hρ0) hD.le
  have hsq : (2 * min x (D - x) / D) ^ 2 ≤ Real.sin (π * min x (D - x) / D) ^ 2 :=
    pow_le_pow_left₀ h2 hs 2
  have e2 : 4 * D ^ 2 * (2 * min x (D - x) / D) ^ 2 = 16 * (min x (D - x)) ^ 2 := by
    first
      | (field_simp; ring)
      | field_simp
  rw [hsin]
  calc 16 * (min x (D - x)) ^ 2 = 4 * D ^ 2 * (2 * min x (D - x) / D) ^ 2 := e2.symm
    _ ≤ 4 * D ^ 2 * Real.sin (π * min x (D - x) / D) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

variable {d : ℕ} [NeZero (d * d)]

/-- The sampled form `h ∑_j (d² ‖b j − b (j + 1)‖² + V_d (x_j) ‖b j‖²)` of `Q_d`. -/
def oscForm (d : ℕ) [NeZero (d * d)] (b : ZMod (d * d) → ℂ) : ℝ :=
  1 / (d : ℝ) * ∑ j : ZMod (d * d), ((d : ℝ) ^ 2 * ‖b j - b (j + 1)‖ ^ 2 +
    4 * (d : ℝ) ^ 2 * Real.sin (π * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 * ‖b j‖ ^ 2)

/-- `oscForm d b = h · Re ⟨b, Q_d b⟩`. -/
theorem oscForm_eq_re_ip (b : ZMod (d * d) → ℂ) :
    oscForm d b = 1 / (d : ℝ) * (ip b (oscQ d b)).re := by
  unfold oscForm
  rw [re_ip_oscQ_eq_sum]

/-- At the nodes: `16 ρ (x_j)² ≤ 4 d² sin² (π j.val / d²)`. -/
theorem node_potential_ge (hd : 0 < d) (j : ZMod (d * d)) :
    16 * (min ((j.val : ℝ) / d) ((d : ℝ) - (j.val : ℝ) / d)) ^ 2 ≤
      4 * (d : ℝ) ^ 2 * Real.sin (π * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlt : (j.val : ℝ) < (d : ℝ) * d := by exact_mod_cast ZMod.val_lt j
  have hx0 : 0 ≤ (j.val : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hdR.le
  have hxd : (j.val : ℝ) / d ≤ d := by
    rw [div_le_iff₀ hdR]
    linarith
  have e : π * (j.val : ℝ) / (d : ℝ) ^ 2 = π * ((j.val : ℝ) / d) / d := by ring
  rw [e]
  exact potential_ge_sq hdR hx0 hxd

/-- `K_d ≤ q_d (b)`: the kinetic part is at most the form. -/
theorem kinetic_le_oscForm (b : ZMod (d * d) → ℂ) :
    1 / (d : ℝ) * ∑ j : ZMod (d * d), (d : ℝ) ^ 2 * ‖b j - b (j + 1)‖ ^ 2 ≤ oscForm d b := by
  unfold oscForm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply sum_le_sum
  intro j _
  have : 0 ≤ 4 * (d : ℝ) ^ 2 * Real.sin (π * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 * ‖b j‖ ^ 2 := by
    positivity
  linarith

/-- The finite part of (A2): `h ∑_j ρ (x_j)² ‖b j‖² ≤ q_d (b) / 16`. -/
theorem moment_le_oscForm (hd : 0 < d) (b : ZMod (d * d) → ℂ) :
    1 / (d : ℝ) * ∑ j : ZMod (d * d),
        (min ((j.val : ℝ) / d) ((d : ℝ) - (j.val : ℝ) / d)) ^ 2 * ‖b j‖ ^ 2
      ≤ oscForm d b / 16 := by
  have key : ∀ j : ZMod (d * d),
      16 * ((min ((j.val : ℝ) / d) ((d : ℝ) - (j.val : ℝ) / d)) ^ 2 * ‖b j‖ ^ 2) ≤
        (d : ℝ) ^ 2 * ‖b j - b (j + 1)‖ ^ 2 +
          4 * (d : ℝ) ^ 2 * Real.sin (π * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2 * ‖b j‖ ^ 2 := by
    intro j
    have hp := node_potential_ge hd j
    have h1 : 0 ≤ (d : ℝ) ^ 2 * ‖b j - b (j + 1)‖ ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖b j‖)
    linarith
  have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset (ZMod (d * d)))) => key j)
  rw [← mul_sum] at hs
  have hd0 : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hm := mul_le_mul_of_nonneg_left hs hd0.le
  unfold oscForm
  linarith

end BLT

end

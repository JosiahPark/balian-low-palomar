module

public import BLTAudit.PeriodizedOperator

@[expose] public section

/-!
# L4h2 (support). Integer representatives of `ZMod N` and the centred window

Elementary facts about the cast `ℤ → ZMod N` used by the transfer of grid vectors to the continuum
(roadmap item L4h2, `BLTAudit/OscillatorTransfer.lean`). This file proves:

* `intCast_injOn_Icc`: for `2 M < N` the cast is injective on `[−M, M]`, hence
  `sum_Icc_intCast_le`: `∑_{|m| ≤ M} F (m) ≤ ∑_j F j` for `F ≥ 0`;
* `centredWindow N = [−⌊N/2⌋, N − ⌊N/2⌋)` (a set of `N` consecutive integers) and
  `sum_eq_sum_centredWindow`: `∑_j F j = ∑_{m ∈ centredWindow N} F (m)`, plus
  `two_mul_abs_le_of_mem_centredWindow`: `2 |m| ≤ N` on the window;
* `radius_intCast`: for `2 |m| ≤ d²` the circular radius `min (j.val/d) (d − j.val/d)` of `j = (m : ZMod (d*d))`
  equals `|m| / d`;
* `sin_sq_intCast`: `sin² (π (m : ZMod (d*d)).val / d²) = sin² (π |m| / d²)` for every `m : ℤ`.

Not proved here: any estimate on `oscForm`, on spline transfers or on eigenvalues; nothing toward the lower limits
L4h2 themselves, and nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- Two integers whose difference lies in `(−N, N)` and which agree in `ZMod N` are equal. -/
theorem window_eq_of_intCast_eq {N : ℕ} {a b : ℤ} (hab : (a : ZMod N) = (b : ZMod N))
    (h1 : b - a < (N : ℤ)) (h2 : a - b < (N : ℤ)) : a = b := by
  have hdvd : (N : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp hab
  have habs : |b - a| < (N : ℤ) := abs_lt.mpr ⟨by linarith, h1⟩
  have h0 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  linarith

/-- For `2 M < N` the cast `ℤ → ZMod N` is injective on `[−M, M]`. -/
theorem intCast_injOn_Icc {N : ℕ} [NeZero N] {M : ℕ} (h : 2 * M < N) :
    Set.InjOn (fun m : ℤ => (m : ZMod N)) (Finset.Icc (-(M : ℤ)) M : Set ℤ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
  have hN : 2 * (M : ℤ) < (N : ℤ) := by omega
  exact window_eq_of_intCast_eq hab (by linarith [ha'.1, hb'.2]) (by linarith [ha'.2, hb'.1])

/-- For `2 M < N` and `F ≥ 0`: `∑_{|m| ≤ M} F (m) ≤ ∑_{j : ZMod N} F j`. -/
theorem sum_Icc_intCast_le {N : ℕ} [NeZero N] {M : ℕ} (h : 2 * M < N) (F : ZMod N → ℝ)
    (hF : ∀ j, 0 ≤ F j) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, F (m : ZMod N) ≤ ∑ j, F j := by
  have himg : ∑ j ∈ (Finset.Icc (-(M : ℤ)) M).image (fun m : ℤ => (m : ZMod N)), F j =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, F (m : ZMod N) :=
    Finset.sum_image (intCast_injOn_Icc h)
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hF j)

/-- The centred window `[−⌊N/2⌋, N − ⌊N/2⌋)` of representatives of `ZMod N`. -/
def centredWindow (N : ℕ) : Finset ℤ := Finset.Ico (-((N / 2 : ℕ) : ℤ)) ((N : ℤ) - ((N / 2 : ℕ) : ℤ))

/-- The cast `ℤ → ZMod N` is injective on the centred window. -/
theorem window_injOn (N : ℕ) :
    Set.InjOn (fun m : ℤ => (m : ZMod N)) (centredWindow N : Set ℤ) := by
  intro a ha b hb hab
  have ha' : a ∈ centredWindow N := Finset.mem_coe.mp ha
  have hb' : b ∈ centredWindow N := Finset.mem_coe.mp hb
  rw [centredWindow, Finset.mem_Ico] at ha' hb'
  exact window_eq_of_intCast_eq hab (by linarith [ha'.1, hb'.2]) (by linarith [ha'.2, hb'.1])

/-- The centred window has `N` elements. -/
theorem window_card (N : ℕ) : (centredWindow N).card = N := by
  rw [centredWindow, Int.card_Ico]
  have e : (N : ℤ) - ((N / 2 : ℕ) : ℤ) - -((N / 2 : ℕ) : ℤ) = (N : ℤ) := by ring
  first
    | (rw [e, Int.toNat_natCast])
    | omega

/-- Summing over `ZMod N` is summing over the centred window of integer representatives. -/
theorem sum_eq_sum_centredWindow {N : ℕ} [NeZero N] (F : ZMod N → ℝ) :
    ∑ j, F j = ∑ m ∈ centredWindow N, F (m : ZMod N) := by
  have hinj := window_injOn N
  have himg : (centredWindow N).image (fun m : ℤ => (m : ZMod N)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, window_card, ZMod.card]
  calc ∑ j, F j = ∑ j ∈ (centredWindow N).image (fun m : ℤ => (m : ZMod N)), F j := by
        rw [himg]
    _ = ∑ m ∈ centredWindow N, F (m : ZMod N) := Finset.sum_image hinj

/-- On the centred window, `2 |m| ≤ N`. -/
theorem two_mul_abs_le_of_mem_centredWindow {N : ℕ} {m : ℤ} (hm : m ∈ centredWindow N) :
    2 * |m| ≤ (N : ℤ) := by
  rw [centredWindow, Finset.mem_Ico] at hm
  obtain ⟨h1, h2⟩ := hm
  rcases le_or_gt 0 m with h0 | h0
  · rw [abs_of_nonneg h0]
    omega
  · rw [abs_of_neg h0]
    omega

/-- `[NeZero (d * d)]` forces `0 < d`. -/
theorem window_natCast_pos (d : ℕ) [NeZero (d * d)] : (0 : ℝ) < d := by
  have hdd : d * d ≠ 0 := NeZero.ne (d * d)
  have hd : d ≠ 0 := fun h => hdd (by rw [h, Nat.zero_mul])
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)

/-- If `0 ≤ r < n` and `n ∣ m − r`, then `(m : ZMod n).val = r`. -/
theorem window_val_eq_of_dvd {n : ℕ} [NeZero n] {m r : ℤ} (h0 : 0 ≤ r) (h1 : r < (n : ℤ))
    (hc : (n : ℤ) ∣ m - r) : (((m : ZMod n).val : ℕ) : ℤ) = r := by
  have hv0 : (0 : ℤ) ≤ (((m : ZMod n).val : ℕ) : ℤ) := Int.natCast_nonneg _
  have hv1 : (((m : ZMod n).val : ℕ) : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hcast : (((((m : ZMod n).val : ℕ) : ℤ)) : ZMod n) = ((m : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hc' : (n : ℤ) ∣ m - (((m : ZMod n).val : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hc'
  have hdvd : (n : ℤ) ∣ (((m : ZMod n).val : ℕ) : ℤ) - r :=
    ⟨a - b, by linear_combination ha - hb⟩
  have habs : |(((m : ZMod n).val : ℕ) : ℤ) - r| < (n : ℤ) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : (((m : ZMod n).val : ℕ) : ℤ) - r = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  linarith

/-- For `0 ≤ m` with `2 m ≤ n`: `(m : ZMod n).val = m`. -/
theorem window_val_of_nonneg {n : ℕ} [NeZero n] {m : ℤ} (h0 : 0 ≤ m) (h : 2 * m ≤ (n : ℤ)) :
    (((m : ZMod n).val : ℕ) : ℤ) = m := by
  have hn : n ≠ 0 := NeZero.ne n
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
  refine window_val_eq_of_dvd h0 (by omega) ?_
  rw [sub_self]
  exact dvd_zero _

/-- For `m < 0` with `2 (−m) ≤ n`: `(m : ZMod n).val = m + n`. -/
theorem window_val_of_neg {n : ℕ} [NeZero n] {m : ℤ} (h0 : m < 0) (h : 2 * -m ≤ (n : ℤ)) :
    (((m : ZMod n).val : ℕ) : ℤ) = m + n := by
  exact window_val_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩

/-- **Radius of a centred representative.** For `2 |m| ≤ d²`, the circular radius of `(m : ZMod (d*d))`
(as in `node_potential_ge`/`moment_le_oscForm`) is `|m| / d`. -/
theorem radius_intCast {d : ℕ} [NeZero (d * d)] {m : ℤ} (hm : 2 * |m| ≤ ((d * d : ℕ) : ℤ)) :
    min (((m : ZMod (d * d)).val : ℝ) / d) ((d : ℝ) - ((m : ZMod (d * d)).val : ℝ) / d) = |(m : ℝ)| / d := by
  have hdpos : (0 : ℝ) < d := window_natCast_pos d
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hmR : 2 * |(m : ℝ)| ≤ (d : ℝ) * (d : ℝ) := by
    have h2 : ((2 * |m| : ℤ) : ℝ) ≤ (((d * d : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr hm
    push_cast at h2
    linarith
  rcases le_or_gt 0 m with h0 | h0
  · have hm' : 2 * m ≤ ((d * d : ℕ) : ℤ) := by
      rw [abs_of_nonneg h0] at hm
      exact hm
    have hvZ : (((m : ZMod (d * d)).val : ℕ) : ℤ) = m := window_val_of_nonneg h0 hm'
    have hvR : (((m : ZMod (d * d)).val : ℕ) : ℝ) = (m : ℝ) := by
      have h2 : ((((m : ZMod (d * d)).val : ℕ) : ℤ) : ℝ) = ((m : ℤ) : ℝ) := by rw [hvZ]
      push_cast at h2
      linarith
    have h0R : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h0
    rw [abs_of_nonneg h0R] at hmR
    rw [hvR, abs_of_nonneg h0R]
    apply min_eq_left
    have key : ((m : ℝ) + (m : ℝ)) / d ≤ d := by
      rw [div_le_iff₀ hdpos]
      linarith
    have e3 : ((m : ℝ) + (m : ℝ)) / d = (m : ℝ) / d + (m : ℝ) / d := by ring
    linarith
  · have hm' : 2 * -m ≤ ((d * d : ℕ) : ℤ) := by
      rw [abs_of_neg h0] at hm
      exact hm
    have hvZ : (((m : ZMod (d * d)).val : ℕ) : ℤ) = m + ((d * d : ℕ) : ℤ) := window_val_of_neg h0 hm'
    have hvR : (((m : ZMod (d * d)).val : ℕ) : ℝ) = (m : ℝ) + (d : ℝ) * (d : ℝ) := by
      have h2 : ((((m : ZMod (d * d)).val : ℕ) : ℤ) : ℝ) = ((m + ((d * d : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [hvZ]
      push_cast at h2
      linarith
    have h0R : (m : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg h0R] at hmR
    rw [hvR, abs_of_neg h0R]
    have e1 : ((m : ℝ) + (d : ℝ) * (d : ℝ)) / d = (m : ℝ) / d + d := by
      first
        | (rw [add_div, mul_div_assoc, div_self hd0, mul_one])
        | (field_simp; ring)
        | field_simp
    have e2 : (d : ℝ) - ((m : ℝ) / d + d) = -(m : ℝ) / d := by ring
    rw [e1, e2]
    apply min_eq_right
    have key : (-(m : ℝ) - (m : ℝ)) / d ≤ d := by
      rw [div_le_iff₀ hdpos]
      linarith
    have e3 : (-(m : ℝ) - (m : ℝ)) / d = -(m : ℝ) / d - (m : ℝ) / d := by ring
    linarith

/-- `(m : ZMod n).val = m + k n` for some integer `k` (as reals). -/
theorem window_val_real_eq {n : ℕ} [NeZero n] (m : ℤ) :
    ∃ k : ℤ, (((m : ZMod n).val : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) * (n : ℝ) := by
  have hcast : (((((m : ZMod n).val : ℕ) : ℤ)) : ZMod n) = ((m : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  refine ⟨-b, ?_⟩
  have hbR := congrArg (Int.cast : ℤ → ℝ) hb
  push_cast at hbR ⊢
  linear_combination (-1 : ℝ) * hbR

/-- **The potential at a representative.** `sin² (π (m : ZMod (d*d)).val / d²) = sin² (π |m| / d²)`. -/
theorem sin_sq_intCast (d : ℕ) [NeZero (d * d)] (m : ℤ) :
    Real.sin (Real.pi * ((m : ZMod (d * d)).val : ℝ) / (d : ℝ) ^ 2) ^ 2 =
      Real.sin (Real.pi * |(m : ℝ)| / (d : ℝ) ^ 2) ^ 2 := by
  have hD : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (window_natCast_pos d).ne'
  obtain ⟨k, hk⟩ := window_val_real_eq (n := d * d) m
  have hn : ((d * d : ℕ) : ℝ) = (d : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hn] at hk
  rw [hk, sin_sq_shift hD (m : ℝ) k]
  rcases le_or_gt 0 (m : ℝ) with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg h0,
      show Real.pi * -(m : ℝ) / (d : ℝ) ^ 2 = -(Real.pi * (m : ℝ) / (d : ℝ) ^ 2) by ring,
      Real.sin_neg, neg_sq]

end BLT

end

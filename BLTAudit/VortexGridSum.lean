module

public import BLTAudit.GaussGridLower
public import BLTAudit.SingularCell

@[expose] public section

/-!
# H16 (first step). The shell count for the grid around the Gaussian Zak zero (§3.2)

Paper §3.2, after (U7): "a shell `r ≍ ρ_k = 2^k h` has at most `C (ρ_k / h)²` grid sites", used
three times: for (U7), for (U8) and for the cell errors before (U10). Here `h = 1/d`, the grid
points are `gridPt q r = (−q)/d − (r/d) i` (the variable `z = y − x i` of H6 at `x = r/d`,
`y = (−q)/d`, as in `gaussPhase d q r` of H2) and `z₀ = zakZeroPt`. Proved here, for every
`d ≥ 1` (oddness of `d` is not used):

* `card_Icc_ceil_floor_le`: at most `2L + 1` integers lie in `[x − L, x + L]`;
* `card_le_of_int_box`: a finite family indexed injectively by integer pairs `(a p, b p)` with
  `|a p − x| ≤ L` and `|b p − y| ≤ L` has at most `(2L + 1)²` members;
* `abs_val_sub_le_of_gridPt`: `‖gridPt q r − z₀‖ ≤ R` gives `|(−q).val − d/2| ≤ R d` and
  `|r.val − d/2| ≤ R d`;
* `card_gridPt_closedBall_le`: a set `S` of grid indices with `‖gridPt − z₀‖ ≤ R` on `S` has
  `#S ≤ (2 R d + 1)²`;
* `card_gridPt_core_le`: at most `81` grid points have `‖gridPt − z₀‖ ≤ 4h` ("only `O(1)` sites
  with `r < 4h`");
* `card_gridPt_shell_le`: **the shell count**: for `h ≤ ρ`, a set of grid indices with
  `‖gridPt − z₀‖ ≤ 2ρ` has at most `25 (ρ/h)² = 25 (ρ d)²` elements;
* `sum_gridPt_shell_le`: hence `∑_S f ≤ 25 (ρ d)² M` when `f ≤ M` on such a set, `0 ≤ M`;
* `sum_gridPt_shell_inv_sq_le`: on a shell `ρ ≤ ‖gridPt − z₀‖ ≤ 2ρ` with `h ≤ ρ`,
  `∑ h² / ‖gridPt − z₀‖² ≤ 25` (one dyadic shell of the main term of (U10) and of (U12));
* `sum_gridPt_shell_cell_error_le`: on such a shell with `4h ≤ ρ`, the cell errors of G4
  (`setIntegral_inv_sq_gridSquare`, the squares of side `h` centred at `gridPt − z₀`) sum to at
  most `100 h / ρ = 100 / (ρ d)`: the paper's "`C h / ρ_k = C 2^{-k}`".

What this file does NOT prove: the sum over the dyadic shells (the geometric series that makes
the errors `O(1)` and the main term `O(log d)`); that the squares of distinct grid points
overlap only in null sets; the strips at the two circles; the value `2π log (R / 4h)` of the
integral over the annulus; (U7), (U8), (U9), (U10); the statement `vortex_grid_sum` of roadmap
item H16 itself. It proves nothing toward [HL], and neither [HV], [HV₂], [HW], [HU],
Proposition 3.1 (U4), Theorem 4.1 nor Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

open MeasureTheory

namespace BLT

/-- At most `2L + 1` integers lie in `[x − L, x + L]`. -/
theorem card_Icc_ceil_floor_le (x : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ((Finset.Icc ⌈x - L⌉ ⌊x + L⌋).card : ℝ) ≤ 2 * L + 1 := by
  have hA : x - L ≤ (⌈x - L⌉ : ℝ) := Int.le_ceil (x - L)
  have hB : (⌊x + L⌋ : ℝ) ≤ x + L := Int.floor_le (x + L)
  by_cases hle : ⌈x - L⌉ ≤ ⌊x + L⌋ + 1
  · have hcard : ((Finset.Icc ⌈x - L⌉ ⌊x + L⌋).card : ℤ) = ⌊x + L⌋ + 1 - ⌈x - L⌉ :=
      Int.card_Icc_of_le _ _ hle
    have hcardR : ((Finset.Icc ⌈x - L⌉ ⌊x + L⌋).card : ℝ) =
        (⌊x + L⌋ : ℝ) + 1 - (⌈x - L⌉ : ℝ) := by
      first
        | exact_mod_cast hcard
        | (have h := congrArg (Int.cast : ℤ → ℝ) hcard;
           rw [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one] at h; exact h)
    rw [hcardR]
    linarith
  · have hempty : Finset.Icc ⌈x - L⌉ ⌊x + L⌋ = ∅ :=
      Finset.Icc_eq_empty fun h => hle (h.trans (lt_add_one _).le)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    linarith

/-- A finite family indexed injectively by integer pairs in a box of half-side `L` has at most
`(2L + 1)²` members. -/
theorem card_le_of_int_box {ι : Type*} (S : Finset ι) (a b : ι → ℤ)
    (hinj : ∀ p ∈ S, ∀ p' ∈ S, a p = a p' → b p = b p' → p = p') {x y L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ p ∈ S, |(a p : ℝ) - x| ≤ L) (hb : ∀ p ∈ S, |(b p : ℝ) - y| ≤ L) :
    (S.card : ℝ) ≤ (2 * L + 1) ^ 2 := by
  have hcard : S.card ≤
      (Finset.Icc ⌈x - L⌉ ⌊x + L⌋ ×ˢ Finset.Icc ⌈y - L⌉ ⌊y + L⌋).card := by
    refine Finset.card_le_card_of_injOn (fun p => (a p, b p)) ?_ ?_
    · intro p hp
      have hpS : p ∈ S := Finset.mem_coe.mp hp
      obtain ⟨ha1, ha2⟩ := abs_le.mp (ha p hpS)
      obtain ⟨hb1, hb2⟩ := abs_le.mp (hb p hpS)
      have h1 : ⌈x - L⌉ ≤ a p := Int.ceil_le.mpr (by linarith)
      have h2 : a p ≤ ⌊x + L⌋ := Int.le_floor.mpr (by linarith)
      have h3 : ⌈y - L⌉ ≤ b p := Int.ceil_le.mpr (by linarith)
      have h4 : b p ≤ ⌊y + L⌋ := Int.le_floor.mpr (by linarith)
      exact Finset.mem_coe.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩)
    · intro p hp p' hp' heq
      exact hinj p (Finset.mem_coe.mp hp) p' (Finset.mem_coe.mp hp')
        (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  rw [Finset.card_product] at hcard
  have hcardR : (S.card : ℝ) ≤ ((Finset.Icc ⌈x - L⌉ ⌊x + L⌋).card : ℝ) *
      ((Finset.Icc ⌈y - L⌉ ⌊y + L⌋).card : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr hcard
  have h3 : ((Finset.Icc ⌈x - L⌉ ⌊x + L⌋).card : ℝ) *
      ((Finset.Icc ⌈y - L⌉ ⌊y + L⌋).card : ℝ) ≤ (2 * L + 1) * (2 * L + 1) :=
    mul_le_mul (card_Icc_ceil_floor_le x hL) (card_Icc_ceil_floor_le y hL) (Nat.cast_nonneg _)
      (by linarith)
  rw [pow_two]
  exact hcardR.trans h3

/-- The grid point `z = y − x i` at `x = r/d`, `y = (−q)/d`: the argument of `θ` in
`gaussPhase d q r` (H2), as in `odd_grid_norm_sub_zakZeroPt` (H9). -/
def gridPt {d : ℕ} (q r : ZMod d) : ℂ :=
  ((((-q).val : ℝ) / (d : ℝ) : ℝ) : ℂ) - (((r.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I

variable {d : ℕ} [NeZero d]

/-- A grid point within `R` of `z₀` has both integer coordinates within `R d` of `d/2`. -/
theorem abs_val_sub_le_of_gridPt (q r : ZMod d) {R : ℝ} (hR : 0 ≤ R)
    (h : ‖gridPt q r - zakZeroPt‖ ≤ R) :
    |((-q).val : ℝ) - (d : ℝ) / 2| ≤ R * (d : ℝ) ∧ |(r.val : ℝ) - (d : ℝ) / 2| ≤ R * (d : ℝ) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsq : ‖gridPt q r - zakZeroPt‖ ^ 2 =
      ((r.val : ℝ) / (d : ℝ) - 1 / 2) ^ 2 + (((-q).val : ℝ) / (d : ℝ) - 1 / 2) ^ 2 :=
    norm_sub_zakZeroPt_sq ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ))
  have hle : ‖gridPt q r - zakZeroPt‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hX : 0 ≤ ((r.val : ℝ) / (d : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
  have hY : 0 ≤ (((-q).val : ℝ) / (d : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
  have hx : |(r.val : ℝ) / (d : ℝ) - 1 / 2| ≤ R := abs_le_of_sq_le_sq (by linarith) hR
  have hy : |((-q).val : ℝ) / (d : ℝ) - 1 / 2| ≤ R := abs_le_of_sq_le_sq (by linarith) hR
  have key : ∀ t : ℝ, |t / (d : ℝ) - 1 / 2| ≤ R → |t - (d : ℝ) / 2| ≤ R * (d : ℝ) := by
    intro t ht
    have e : t - (d : ℝ) / 2 = (t / (d : ℝ) - 1 / 2) * (d : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ t hd.ne']
      ring
    rw [e, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right ht hd.le
  exact ⟨key _ hy, key _ hx⟩

/-- A set of grid indices whose points lie within `R` of `z₀` has at most `(2 R d + 1)²`
elements. -/
theorem card_gridPt_closedBall_le (S : Finset (ZMod d × ZMod d)) {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ p ∈ S, ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ R) :
    (S.card : ℝ) ≤ (2 * (R * (d : ℝ)) + 1) ^ 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hinj : ∀ p ∈ S, ∀ p' ∈ S, (((-p.1).val : ℕ) : ℤ) = (((-p'.1).val : ℕ) : ℤ) →
      ((p.2.val : ℕ) : ℤ) = ((p'.2.val : ℕ) : ℤ) → p = p' := by
    intro p _ p' _ h1 h2
    have e1 : -p.1 = -p'.1 :=
      ZMod.val_injective d (by first | omega | exact Nat.cast_injective h1)
    have e2 : p.2 = p'.2 :=
      ZMod.val_injective d (by first | omega | exact Nat.cast_injective h2)
    exact Prod.ext (neg_injective e1) e2
  have ha : ∀ p ∈ S, |((((-p.1).val : ℕ) : ℤ) : ℝ) - (d : ℝ) / 2| ≤ R * (d : ℝ) := by
    intro p hp
    rw [Int.cast_natCast]
    exact (abs_val_sub_le_of_gridPt p.1 p.2 hR (hS p hp)).1
  have hb : ∀ p ∈ S, |(((p.2.val : ℕ) : ℤ) : ℝ) - (d : ℝ) / 2| ≤ R * (d : ℝ) := by
    intro p hp
    rw [Int.cast_natCast]
    exact (abs_val_sub_le_of_gridPt p.1 p.2 hR (hS p hp)).2
  exact card_le_of_int_box S (fun p => (((-p.1).val : ℕ) : ℤ)) (fun p => ((p.2.val : ℕ) : ℤ))
    hinj (mul_nonneg hR hd.le) ha hb

/-- At most `81` grid points lie within `4h = 4/d` of `z₀`. -/
theorem card_gridPt_core_le (S : Finset (ZMod d × ZMod d))
    (hS : ∀ p ∈ S, ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 4 / (d : ℝ)) : (S.card : ℝ) ≤ 81 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hcard := card_gridPt_closedBall_le S (div_nonneg (by norm_num) hd.le) hS
  rw [div_mul_cancel₀ (4 : ℝ) hd.ne'] at hcard
  exact hcard.trans (by norm_num)

/-- **The shell count.** For `h = 1/d ≤ ρ`, a set of grid indices whose points lie within `2ρ`
of `z₀` has at most `25 (ρ/h)² = 25 (ρ d)²` elements. -/
theorem card_gridPt_shell_le (S : Finset (ZMod d × ZMod d)) {ρ : ℝ} (hρ : 1 / (d : ℝ) ≤ ρ)
    (hS : ∀ p ∈ S, ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * ρ) :
    (S.card : ℝ) ≤ 25 * (ρ * (d : ℝ)) ^ 2 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 : 1 ≤ ρ * (d : ℝ) := (div_le_iff₀ hd).mp hρ
  have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  have hcard := card_gridPt_closedBall_le S (by linarith : (0 : ℝ) ≤ 2 * ρ) hS
  have h2 : (2 * (2 * ρ * (d : ℝ)) + 1) ^ 2 ≤ 25 * (ρ * (d : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (ρ * (d : ℝ) - 1)]
  exact hcard.trans h2

/-- A function bounded by `M ≥ 0` on such a set sums to at most `25 (ρ d)² M`. -/
theorem sum_gridPt_shell_le (S : Finset (ZMod d × ZMod d)) {ρ : ℝ} (hρ : 1 / (d : ℝ) ≤ ρ)
    (hS : ∀ p ∈ S, ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * ρ) (f : ZMod d × ZMod d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ p ∈ S, f p ≤ M) : ∑ p ∈ S, f p ≤ 25 * (ρ * (d : ℝ)) ^ 2 * M := by
  have h1 : ∑ p ∈ S, f p ≤ S.card • M := Finset.sum_le_card_nsmul S f M hf
  rw [nsmul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (card_gridPt_shell_le S hρ hS) hM)

/-- One dyadic shell of the main term: `∑ h² / ‖gridPt − z₀‖² ≤ 25` over grid points with
`ρ ≤ ‖gridPt − z₀‖ ≤ 2ρ`, `h = 1/d ≤ ρ`. -/
theorem sum_gridPt_shell_inv_sq_le (S : Finset (ZMod d × ZMod d)) {ρ : ℝ}
    (hρ : 1 / (d : ℝ) ≤ ρ)
    (hS : ∀ p ∈ S, ρ ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * ρ) :
    ∑ p ∈ S, (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2 ≤ 25 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hρ0 : 0 < ρ := lt_of_lt_of_le (one_div_pos.mpr hd) hρ
  have hdne : (d : ℝ) ≠ 0 := hd.ne'
  have hρne : ρ ≠ 0 := hρ0.ne'
  have hsum := sum_gridPt_shell_le S hρ (fun p hp => (hS p hp).2)
    (fun p => (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2)
    (div_nonneg (sq_nonneg _) (sq_nonneg _) : (0 : ℝ) ≤ (1 / (d : ℝ)) ^ 2 / ρ ^ 2)
    (fun p hp => div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hρ0 2)
      (pow_le_pow_left₀ hρ0.le (hS p hp).1 2))
  have e : 25 * (ρ * (d : ℝ)) ^ 2 * ((1 / (d : ℝ)) ^ 2 / ρ ^ 2) = 25 := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [(by ring : 25 * (ρ * (d : ℝ)) ^ 2 * ((1 / (d : ℝ)) ^ 2 / ρ ^ 2) =
            25 * (ρ ^ 2 * (d : ℝ) ^ 2 / (ρ ^ 2 * (d : ℝ) ^ 2))),
          div_self (mul_ne_zero (pow_ne_zero 2 hρne) (pow_ne_zero 2 hdne)), mul_one])
  exact hsum.trans_eq e

/-- The cell errors of G4 on one dyadic shell: for `4h ≤ ρ`, `h = 1/d`, they sum to at most
`100 h / ρ`. -/
theorem sum_gridPt_shell_cell_error_le (S : Finset (ZMod d × ZMod d)) {ρ : ℝ}
    (hρ : 4 / (d : ℝ) ≤ ρ)
    (hS : ∀ p ∈ S, ρ ≤ ‖gridPt p.1 p.2 - zakZeroPt‖ ∧ ‖gridPt p.1 p.2 - zakZeroPt‖ ≤ 2 * ρ) :
    ∑ p ∈ S, |(∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹) -
        (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2| ≤ 100 / (ρ * (d : ℝ)) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  have h4 : 4 * (1 / (d : ℝ)) ≤ ρ := by
    rw [mul_one_div]
    exact hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 1 / (d : ℝ) ≤ ρ := by linarith
  have hdne : (d : ℝ) ≠ 0 := hd.ne'
  have hρne : ρ ≠ 0 := hρ0.ne'
  have h40 : (0 : ℝ) ≤ 4 * (1 / (d : ℝ)) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg h1d.le 3)
  have hsum := sum_gridPt_shell_le S hρ1 (fun p hp => (hS p hp).2)
    (fun p => |(∫ w in gridSquare (gridPt p.1 p.2 - zakZeroPt) (1 / (d : ℝ)), (‖w‖ ^ 2)⁻¹) -
        (1 / (d : ℝ)) ^ 2 / ‖gridPt p.1 p.2 - zakZeroPt‖ ^ 2|)
    (div_nonneg h40 (pow_nonneg hρ0.le 3) : (0 : ℝ) ≤ 4 * (1 / (d : ℝ)) ^ 3 / ρ ^ 3)
    (fun p hp => (setIntegral_inv_sq_gridSquare h1d (h4.trans (hS p hp).1)).trans
      (div_le_div_of_nonneg_left h40 (pow_pos hρ0 3) (pow_le_pow_left₀ hρ0.le (hS p hp).1 3)))
  have e : 25 * (ρ * (d : ℝ)) ^ 2 * (4 * (1 / (d : ℝ)) ^ 3 / ρ ^ 3) = 100 / (ρ * (d : ℝ)) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [(by ring : 25 * (ρ * (d : ℝ)) ^ 2 * (4 * (1 / (d : ℝ)) ^ 3 / ρ ^ 3) =
            100 * (ρ ^ 2 * (d : ℝ) ^ 2) / (ρ ^ 3 * (d : ℝ) ^ 3)),
          div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hρne) (pow_ne_zero 3 hdne))
            (mul_ne_zero hρne hdne)]; ring)
  exact hsum.trans_eq e

end BLT

end

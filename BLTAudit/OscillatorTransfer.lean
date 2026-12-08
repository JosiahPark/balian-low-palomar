module

public import BLTAudit.SplineTransfer
public import BLTAudit.CenteredWindow
public import BLTAudit.OscillatorLowerFromTransfer
public import BLTAudit.OscillatorTail
public import BLTAudit.OscillatorReal
public import BLTAudit.EdgeAngleComparison
public import BLTAudit.OscillatorFactorization

@[expose] public section

/-!
# L4h2 (transfer route). Grid vectors transfer to the continuum test class: `OscTransferHyp`

With `h = 1/d`, a radius `R ≥ 1` and a real grid vector `b : EuclideanSpace ℝ (ZMod (d * d))`, put
`η_R (r) = max 0 (min 1 (2 − r/R))` (`cutR`, equal to `1` on `[0, R]`, to `0` on `[2R, ∞)`, `(1/R)`-Lipschitz),
`c_m = η_R (|m|/d) · b (m mod d²)` for `m : ℤ` (`cutSeq`), `M = ⌈2Rd⌉₊ + 3` (`cutM`), and the transfer

  `T b = splineSum d M c`,  i.e.  `(T b)(x) = ∑_{|m| ≤ M} c_m χ (d x − m)`

with the quadratic B-spline `χ` of `BLTAudit/QuadSpline.lean`. `T = transferMap d R` is linear in `b`, and
`T b` is `C¹` with compact support (`BLTAudit/SplineTransfer.lean`). With `formR d b = oscForm d b = h ⟪b, Q_d b⟫`
(`oscForm_eq_re_ip`, `re_ip_oscQ_eq_inner`), its kinetic and potential parts `oscTKin`, `oscTPot`, the moment
`oscTMom = h ∑ ρ_j² b_j² ≤ formR / 16` (`moment_le_oscForm`) and the mass `oscTMass = h ‖b‖²`, this file proves:

* `oscT_kinetic_sum`: `d ∑_m (c_{m+1} − c_m)² ≤ (1+t) Kin + (1+1/t) (4/R⁴) Mom` for `t > 0` (the cutoff costs
  `|η_{m+1} − η_m| ≤ 1/(Rd)`, and is nonzero only where `|m|/d ≥ R/2`);
* `oscT_potential_sum`: `h ∑_m c_m² 4π² ((|m|+2)/d)² ≤ (1+2h)(1+δ) Pot + (8π² h + 16π² h²) Mass` with
  `δ = π⁴ R² h²`, from `a² − (5/48) a⁴ ≤ 4 sin²(a/2)` (`sq_sub_quartic_le_four_sin_half_sq`) at `a = 2π |m|/d²`;
* `oscT_mass_sum`: `Mass − (1/R²)(formR/16) ≤ h ∑_m c_m²` (the part of `b` beyond radius `R` is controlled by the
  moment, via the centred window of `BLTAudit/CenteredWindow.lean`);
* `oscT_upper`, `oscT_lower`: with File C (`splineSum_kinetic`, `splineSum_potential`, `splineSum_sq_lower`),
  `oscContinuumForm (T b) ≤ formR + (2/R + E_d) formR + e_d Mass` and
  `∫ (T b)² ≥ Mass − ((1/R²)/16 + 25 h²) formR`, with explicit `E_d, e_d = O(h)`;
* `oscTransferHyp`: the named hypothesis `OscTransferHyp` of `BLTAudit/OscillatorLowerFromTransfer.lean`
  (take `R = max 1 (4/ε)` and `d ≥ ⌈16 R⌉₊ + ⌈800 R²/ε⌉₊`).

Not proved here: the conversion of `OscTransferHyp` into the lower limits `OscLowerLimitsHyp` (that is
`osc_lower_limits_of_transfer`, in `BLTAudit/OscillatorLowerFromTransfer.lean`), the spline estimates themselves
(`BLTAudit/SplineTransfer.lean`), or anything about eigenvectors; nothing toward [HA], [HU], [HL], Theorem 4.1 or
Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real MeasureTheory

/-! ### The radial cutoff `cutR` -/

/-- The cutoff `η_R (r) = max 0 (min 1 (2 − r/R))`: `1` on `[0, R]`, `0` on `[2R, ∞)`, `(1/R)`-Lipschitz. -/
def cutR (R r : ℝ) : ℝ := max 0 (min 1 (2 - r / R))

theorem oscT_cutR_nonneg (R r : ℝ) : 0 ≤ cutR R r := by
  unfold cutR
  exact le_max_left _ _

theorem oscT_cutR_le_one (R r : ℝ) : cutR R r ≤ 1 := by
  unfold cutR
  exact max_le (by norm_num) (min_le_left _ _)

theorem oscT_cutR_eq_one {R r : ℝ} (hR : 0 < R) (hr : r ≤ R) : cutR R r = 1 := by
  have h1 : r / R ≤ 1 := (div_le_one hR).mpr hr
  have h2 : 1 ≤ 2 - r / R := by linarith
  unfold cutR
  rw [min_eq_left h2, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem oscT_cutR_eq_zero {R r : ℝ} (hR : 0 < R) (hr : 2 * R ≤ r) : cutR R r = 0 := by
  have h1 : 2 ≤ r / R := (le_div_iff₀ hR).mpr hr
  have h2 : 2 - r / R ≤ 1 := by linarith
  have h3 : 2 - r / R ≤ 0 := by linarith
  unfold cutR
  rw [min_eq_right h2, max_eq_left h3]

/-- `η_R` is `(1/R)`-Lipschitz. -/
theorem oscT_cutR_lipschitz {R : ℝ} (hR : 0 < R) (r r' : ℝ) :
    |cutR R r - cutR R r'| ≤ |r - r'| / R := by
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 - r / R)) 0 (min 1 (2 - r' / R))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (2 - r / R) 1 (2 - r' / R)
  have h1' : max |(0 : ℝ) - 0| |min 1 (2 - r / R) - min 1 (2 - r' / R)| ≤
      |min 1 (2 - r / R) - min 1 (2 - r' / R)| :=
    max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl
  have h2' : max |(1 : ℝ) - 1| |2 - r / R - (2 - r' / R)| ≤ |2 - r / R - (2 - r' / R)| :=
    max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl
  have e : |2 - r / R - (2 - r' / R)| = |r - r'| / R := by
    have e1 : 2 - r / R - (2 - r' / R) = (r' - r) / R := by ring
    rw [e1, abs_div, abs_of_pos hR, abs_sub_comm]
  unfold cutR
  linarith

/-- If the cutoff takes different values at `r` and `r'`, then `max r r' > R`. -/
theorem oscT_cutR_ne {R r r' : ℝ} (hR : 0 < R) (h : cutR R r ≠ cutR R r') : R < max r r' := by
  by_contra hc
  push_neg at hc
  apply h
  rw [oscT_cutR_eq_one hR (le_trans (le_max_left r r') hc),
    oscT_cutR_eq_one hR (le_trans (le_max_right r r') hc)]

/-! ### The sampled form for real vectors -/

/-- The sampled form `oscForm` of a real vector: `formR d b = h ⟪b, Q_d b⟫`. -/
def formR (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) : ℝ :=
  oscForm d (fun j => (b j : ℂ))

/-- The circular radius `ρ_j = min (j.val/d) (d − j.val/d)`. -/
def oscTRad (d : ℕ) (j : ZMod (d * d)) : ℝ :=
  min ((j.val : ℝ) / d) ((d : ℝ) - (j.val : ℝ) / d)

/-- The potential weight `V_d (x_j) = 4 d² sin² (π j.val / d²)`. -/
def oscTPotW (d : ℕ) (j : ZMod (d * d)) : ℝ :=
  4 * (d : ℝ) ^ 2 * Real.sin (π * (j.val : ℝ) / (d : ℝ) ^ 2) ^ 2

/-- Kinetic part `h ∑_j d² (b_j − b_{j+1})²`. -/
def oscTKin (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) : ℝ :=
  1 / (d : ℝ) * ∑ j : ZMod (d * d), (d : ℝ) ^ 2 * (b j - b (j + 1)) ^ 2

/-- Potential part `h ∑_j V_d (x_j) b_j²`. -/
def oscTPot (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) : ℝ :=
  1 / (d : ℝ) * ∑ j : ZMod (d * d), oscTPotW d j * b j ^ 2

/-- Moment `h ∑_j ρ_j² b_j²`. -/
def oscTMom (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) : ℝ :=
  1 / (d : ℝ) * ∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2

/-- Mass `h ∑_j b_j² = h ‖b‖²`. -/
def oscTMass (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) : ℝ :=
  1 / (d : ℝ) * ∑ j : ZMod (d * d), b j ^ 2

theorem oscT_norm_ofReal (x : ℝ) : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem oscT_formR_eq_inner (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    formR d b = 1 / (d : ℝ) * inner ℝ b (oscQR d b) := by
  unfold formR
  rw [oscForm_eq_re_ip, re_ip_oscQ_eq_inner d b b]

theorem oscT_mass_eq_norm (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    oscTMass d b = 1 / (d : ℝ) * ‖b‖ ^ 2 := by
  unfold oscTMass
  rw [norm_sq_eq_sum_sq]

/-- `formR = Kin + Pot`. -/
theorem oscT_formR_eq (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    formR d b = oscTKin d b + oscTPot d b := by
  simp only [formR, oscForm, oscTKin, oscTPot, oscTPotW]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Complex.ofReal_sub, oscT_norm_ofReal, oscT_norm_ofReal]
  ring

theorem oscT_kin_nonneg (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    0 ≤ oscTKin d b := by
  unfold oscTKin
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => by positivity))

theorem oscT_pot_nonneg (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    0 ≤ oscTPot d b := by
  unfold oscTPot oscTPotW
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => by positivity))

theorem oscT_mom_nonneg (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    0 ≤ oscTMom d b := by
  unfold oscTMom
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => by positivity))

theorem oscT_mass_nonneg (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    0 ≤ oscTMass d b := by
  unfold oscTMass
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => by positivity))

theorem oscT_formR_nonneg (d : ℕ) [NeZero (d * d)] (b : EuclideanSpace ℝ (ZMod (d * d))) :
    0 ≤ formR d b := by
  rw [oscT_formR_eq]
  linarith [oscT_kin_nonneg d b, oscT_pot_nonneg d b]

/-- The moment bound `h ∑_j ρ_j² b_j² ≤ formR / 16` (from `moment_le_oscForm`). -/
theorem oscT_mom_le {d : ℕ} [NeZero (d * d)] (hd : 0 < d) (b : EuclideanSpace ℝ (ZMod (d * d))) :
    oscTMom d b ≤ formR d b / 16 := by
  have h := moment_le_oscForm hd (fun j => ((b j : ℝ) : ℂ))
  simp only [oscT_norm_ofReal] at h
  exact h

/-! ### The transfer map -/

/-- The cut and sampled sequence `c_m = η_R (|m|/d) · b (m mod d²)`. -/
def cutSeq (d : ℕ) [NeZero (d * d)] (R : ℝ) (b : EuclideanSpace ℝ (ZMod (d * d))) (m : ℤ) : ℝ :=
  cutR R (|(m : ℝ)| / d) * b (m : ZMod (d * d))

/-- The number of spline nodes `M = ⌈2Rd⌉₊ + 3`. -/
def cutM (d : ℕ) (R : ℝ) : ℕ := ⌈2 * R * d⌉₊ + 3

/-- The transfer `T b = splineSum d (cutM d R) (cutSeq d R b)`, linear in `b`. -/
def transferMap (d : ℕ) [NeZero (d * d)] (R : ℝ) :
    EuclideanSpace ℝ (ZMod (d * d)) →ₗ[ℝ] (ℝ → ℝ) where
  toFun b := splineSum (d : ℝ) (cutM d R) (cutSeq d R b)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, splineSum, cutSeq, PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, splineSum, cutSeq, PiLp.smul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring

theorem oscT_transferMap_apply (d : ℕ) [NeZero (d * d)] (R : ℝ)
    (b : EuclideanSpace ℝ (ZMod (d * d))) :
    transferMap d R b = splineSum (d : ℝ) (cutM d R) (cutSeq d R b) := rfl

/-- Support: `c_m = 0` as soon as `|m| ≥ M − 2`. -/
theorem oscT_cutSeq_support {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (b : EuclideanSpace ℝ (ZMod (d * d))) :
    ∀ m : ℤ, (cutM d R : ℤ) ≤ |m| + 2 → cutSeq d R b m = 0 := by
  intro m hm
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ((⌈2 * R * d⌉₊ : ℕ) : ℤ) + 1 ≤ |m| := by
    have h := hm
    unfold cutM at h
    push_cast at h
    linarith
  have h2 : ((⌈2 * R * d⌉₊ : ℕ) : ℝ) + 1 ≤ |(m : ℝ)| := by
    first
      | exact_mod_cast h1
      | (have h3 := (Int.cast_le (R := ℝ)).mpr h1; push_cast at h3; linarith)
  have h4 : 2 * R * d ≤ ((⌈2 * R * d⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h5 : 2 * R ≤ |(m : ℝ)| / d := by
    rw [le_div_iff₀ hdR]
    linarith
  unfold cutSeq
  rw [oscT_cutR_eq_zero hR h5, zero_mul]

theorem oscT_cutSeq_succ (d : ℕ) [NeZero (d * d)] (R : ℝ) (b : EuclideanSpace ℝ (ZMod (d * d)))
    (m : ℤ) :
    cutSeq d R b (m + 1) = cutR R (|(m : ℝ) + 1| / d) * b ((m : ZMod (d * d)) + 1) := by
  simp only [cutSeq, Int.cast_add, Int.cast_one]

theorem oscT_cutSeq_sq_le {d : ℕ} [NeZero (d * d)] {R : ℝ} (b : EuclideanSpace ℝ (ZMod (d * d)))
    (m : ℤ) : cutSeq d R b m ^ 2 ≤ b (m : ZMod (d * d)) ^ 2 := by
  unfold cutSeq
  have h0 := oscT_cutR_nonneg R (|(m : ℝ)| / d)
  have h1 := oscT_cutR_le_one R (|(m : ℝ)| / d)
  have hη : cutR R (|(m : ℝ)| / d) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have e : (cutR R (|(m : ℝ)| / d) * b (m : ZMod (d * d))) ^ 2 =
      cutR R (|(m : ℝ)| / d) ^ 2 * b (m : ZMod (d * d)) ^ 2 := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hη (sq_nonneg (b (m : ZMod (d * d))))
  linarith

theorem oscT_two_abs_le {d M : ℕ} (hM : 2 * M < d * d) {m : ℤ}
    (hm : m ∈ Finset.Icc (-(M : ℤ)) M) : 2 * |m| ≤ ((d * d : ℕ) : ℤ) := by
  rw [Finset.mem_Icc] at hm
  have h1 : |m| ≤ (M : ℤ) := abs_le.mpr hm
  have h2 : 2 * (M : ℤ) < ((d * d : ℕ) : ℤ) := by exact_mod_cast hM
  linarith

/-! ### Kinetic estimate -/

theorem oscT_sq_add_le {X Y t : ℝ} (ht : 0 < t) :
    (X + Y) ^ 2 ≤ (1 + t) * X ^ 2 + (1 + 1 / t) * Y ^ 2 := by
  have htt : t * (1 / t) = 1 := mul_one_div_cancel ht.ne'
  have e : t * (t * X ^ 2 + 1 / t * Y ^ 2) = t ^ 2 * X ^ 2 + Y ^ 2 := by
    linear_combination Y ^ 2 * htt
  have key : t * (2 * X * Y) ≤ t * (t * X ^ 2 + 1 / t * Y ^ 2) := by
    rw [e]
    nlinarith [sq_nonneg (t * X - Y)]
  have key2 : 2 * X * Y ≤ t * X ^ 2 + 1 / t * Y ^ 2 := le_of_mul_le_mul_left key ht
  nlinarith [key2]

theorem oscT_kin_core {η1 η0 β1 β0 t : ℝ} (ht : 0 < t) (h0 : 0 ≤ η1) (h1 : η1 ≤ 1) :
    (η1 * β1 - η0 * β0) ^ 2 ≤
      (1 + t) * (β0 - β1) ^ 2 + (1 + 1 / t) * ((η1 - η0) ^ 2 * β0 ^ 2) := by
  have e : η1 * β1 - η0 * β0 = η1 * (β1 - β0) + (η1 - η0) * β0 := by ring
  have hX : (η1 * (β1 - β0)) ^ 2 ≤ (β0 - β1) ^ 2 := by
    have hη : η1 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    have e2 : (η1 * (β1 - β0)) ^ 2 = η1 ^ 2 * (β0 - β1) ^ 2 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_right hη (sq_nonneg (β0 - β1))
    linarith
  have hY : ((η1 - η0) * β0) ^ 2 = (η1 - η0) ^ 2 * β0 ^ 2 := by ring
  have ht1 : 0 ≤ 1 + t := by linarith
  have hsq := oscT_sq_add_le (X := η1 * (β1 - β0)) (Y := (η1 - η0) * β0) ht
  rw [e]
  rw [hY] at hsq
  have h3 := mul_le_mul_of_nonneg_left hX ht1
  linarith

theorem oscT_abs_succ_sub (x : ℝ) : |(|x + 1| - |x|)| ≤ 1 := by
  have h := abs_abs_sub_abs_le_abs_sub (x + 1) x
  have e : x + 1 - x = 1 := by ring
  rw [e, abs_one] at h
  exact h

/-- `|η_{m+1} − η_m| ≤ 1/(R d)`. -/
theorem oscT_cut_step_le {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (x : ℝ) :
    |cutR R (|x + 1| / d) - cutR R (|x| / d)| ≤ 1 / (R * d) := by
  have h1 := oscT_cutR_lipschitz hR (|x + 1| / d) (|x| / d)
  have e : |x + 1| / d - |x| / d = (|x + 1| - |x|) / d := by ring
  have h2 : |(|x + 1| / d - |x| / d)| ≤ 1 / d := by
    rw [e, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (oscT_abs_succ_sub x) hd.le
  have h3 : |(|x + 1| / d - |x| / d)| / R ≤ 1 / d / R := div_le_div_of_nonneg_right h2 hR.le
  have e2 : 1 / d / R = 1 / (R * d) := by ring
  linarith

/-- `η_{m+1} ≠ η_m` only where `|m|/d ≥ R/2` (when `2 ≤ R d`). -/
theorem oscT_cut_step_ne {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (hRd : 2 ≤ R * d) {x : ℝ}
    (hne : cutR R (|x + 1| / d) ≠ cutR R (|x| / d)) : R / 2 ≤ |x| / d := by
  have h1 := oscT_cutR_ne hR hne
  have h2 : |x + 1| ≤ |x| + 1 := by
    have := abs_add_le x 1
    rwa [abs_one] at this
  have h3a : |x + 1| / d ≤ |x| / d + 1 / d := by
    have := div_le_div_of_nonneg_right h2 hd.le
    rwa [add_div] at this
  have h3b : |x| / d ≤ |x| / d + 1 / d := by
    have : 0 ≤ 1 / d := by positivity
    linarith
  have h3 : max (|x + 1| / d) (|x| / d) ≤ |x| / d + 1 / d := max_le h3a h3b
  have h4 : 1 / d ≤ R / 2 := by
    rw [div_le_div_iff₀ hd two_pos]
    linarith
  linarith

theorem oscT_cut_step_sq {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (hRd : 2 ≤ R * d) (x : ℝ) :
    (cutR R (|x + 1| / d) - cutR R (|x| / d)) ^ 2 ≤ 4 / (R ^ 4 * d ^ 2) * (|x| / d) ^ 2 := by
  have hC : 0 ≤ 4 / (R ^ 4 * d ^ 2) * (|x| / d) ^ 2 := by positivity
  by_cases hne : cutR R (|x + 1| / d) = cutR R (|x| / d)
  · have h0 : cutR R (|x + 1| / d) - cutR R (|x| / d) = 0 := by rw [hne, sub_self]
    rw [h0]
    linarith
  · have hs := oscT_cut_step_ne hR hd hRd hne
    have hab := oscT_cut_step_le hR hd x
    have h1 : (cutR R (|x + 1| / d) - cutR R (|x| / d)) ^ 2 ≤ (1 / (R * d)) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rwa [sq_abs] at h
    have h2 : (R / 2) ^ 2 ≤ (|x| / d) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    have hR0 : R ≠ 0 := hR.ne'
    have hd0 : d ≠ 0 := hd.ne'
    have hRu : R * (1 / R) = 1 := mul_one_div_cancel hR0
    have h3 : 4 / (R ^ 4 * d ^ 2) * (R / 2) ^ 2 = (1 / (R * d)) ^ 2 := by
      first
        | linear_combination (1 / R) ^ 2 * (1 / d) ^ 2 * (R * (1 / R) + 1) * hRu
        | (field_simp; ring)
        | field_simp
    have h4 : 4 / (R ^ 4 * d ^ 2) * (R / 2) ^ 2 ≤ 4 / (R ^ 4 * d ^ 2) * (|x| / d) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

/-- The kinetic estimate for one step of `c`. -/
theorem oscT_kin_step {d : ℕ} [NeZero (d * d)] {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (hd : 0 < d)
    (hRd : 2 ≤ R * d) (b : EuclideanSpace ℝ (ZMod (d * d))) (m : ℤ) :
    (cutSeq d R b (m + 1) - cutSeq d R b m) ^ 2 ≤
      (1 + t) * (b (m : ZMod (d * d)) - b ((m : ZMod (d * d)) + 1)) ^ 2 +
        (1 + 1 / t) * (4 / (R ^ 4 * (d : ℝ) ^ 2)) *
          ((|(m : ℝ)| / d) ^ 2 * b (m : ZMod (d * d)) ^ 2) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [oscT_cutSeq_succ]
  unfold cutSeq
  have hcore := oscT_kin_core (η0 := cutR R (|(m : ℝ)| / d)) (β1 := b ((m : ZMod (d * d)) + 1))
    (β0 := b (m : ZMod (d * d))) ht (oscT_cutR_nonneg R (|(m : ℝ) + 1| / d))
    (oscT_cutR_le_one R (|(m : ℝ) + 1| / d))
  have hY := oscT_cut_step_sq hR hdR hRd (m : ℝ)
  have hY' := mul_le_mul_of_nonneg_right hY (sq_nonneg (b (m : ZMod (d * d))))
  have ht1 : 0 ≤ 1 + 1 / t := by
    have := one_div_pos.mpr ht
    linarith
  have hY'' := mul_le_mul_of_nonneg_left hY' ht1
  linarith

/-- The weight of the kinetic estimate, as a function on `ZMod (d * d)`. -/
def oscTKinW (d : ℕ) (R t : ℝ) (b : EuclideanSpace ℝ (ZMod (d * d))) (j : ZMod (d * d)) : ℝ :=
  (1 + t) * (b j - b (j + 1)) ^ 2 +
    (1 + 1 / t) * (4 / (R ^ 4 * (d : ℝ) ^ 2)) * (oscTRad d j ^ 2 * b j ^ 2)

theorem oscT_kinW_nonneg {d : ℕ} {R t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (ZMod (d * d)))
    (j : ZMod (d * d)) : 0 ≤ oscTKinW d R t b j := by
  unfold oscTKinW
  have h1 : 0 ≤ 1 + t := by linarith
  have h2 : 0 ≤ 1 + 1 / t := by
    have := one_div_pos.mpr ht
    linarith
  have h3 : 0 ≤ 4 / (R ^ 4 * (d : ℝ) ^ 2) := by positivity
  have h4 : 0 ≤ oscTRad d j ^ 2 * b j ^ 2 := by positivity
  have h5 : 0 ≤ (b j - b (j + 1)) ^ 2 := sq_nonneg _
  exact add_nonneg (mul_nonneg h1 h5) (mul_nonneg (mul_nonneg h2 h3) h4)

theorem oscT_inv_mul_sq {x : ℝ} (hx : x ≠ 0) (S : ℝ) : 1 / x * (x ^ 2 * S) = x * S := by
  have h : x * (1 / x) = 1 := mul_one_div_cancel hx
  linear_combination (x * S) * h

theorem oscT_d_mul_four_div {x R : ℝ} (hx : x ≠ 0) (hR : R ≠ 0) :
    x * (4 / (R ^ 4 * x ^ 2)) = 4 / R ^ 4 * (1 / x) := by
  have h : x * (1 / x) = 1 := mul_one_div_cancel hx
  first
    | linear_combination (4 / R ^ 4 * (1 / x)) * h
    | (field_simp; ring)
    | field_simp

/-- **Kinetic estimate.** `d ∑_m (c_{m+1} − c_m)² ≤ (1+t) Kin + (1+1/t) (4/R⁴) Mom`. -/
theorem oscT_kinetic_sum {d : ℕ} [NeZero (d * d)] {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (hd : 0 < d)
    (hRd : 2 ≤ R * d) (hM : 2 * cutM d R < d * d) (b : EuclideanSpace ℝ (ZMod (d * d))) :
    (d : ℝ) * ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
        (cutSeq d R b (m + 1) - cutSeq d R b m) ^ 2 ≤
      (1 + t) * oscTKin d b + (1 + 1 / t) * (4 / R ^ 4) * oscTMom d b := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hstep : ∀ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
      (cutSeq d R b (m + 1) - cutSeq d R b m) ^ 2 ≤ oscTKinW d R t b (m : ZMod (d * d)) := by
    intro m hm
    have hrad : oscTRad d (m : ZMod (d * d)) = |(m : ℝ)| / d :=
      radius_intCast (oscT_two_abs_le hM hm)
    unfold oscTKinW
    rw [hrad]
    exact oscT_kin_step hR ht hd hRd b m
  have hsumF : ∑ j : ZMod (d * d), oscTKinW d R t b j =
      (1 + t) * ∑ j : ZMod (d * d), (b j - b (j + 1)) ^ 2 +
        (1 + 1 / t) * (4 / (R ^ 4 * (d : ℝ) ^ 2)) *
          ∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2 := by
    unfold oscTKinW
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hK : oscTKin d b = (d : ℝ) * ∑ j : ZMod (d * d), (b j - b (j + 1)) ^ 2 := by
    unfold oscTKin
    rw [← Finset.mul_sum]
    exact oscT_inv_mul_sq hdR.ne' _
  have hMom : oscTMom d b = 1 / (d : ℝ) * ∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2 := rfl
  have hfin : (d : ℝ) * ∑ j : ZMod (d * d), oscTKinW d R t b j =
      (1 + t) * oscTKin d b + (1 + 1 / t) * (4 / R ^ 4) * oscTMom d b := by
    rw [hsumF, hK, hMom]
    have e := oscT_d_mul_four_div hdR.ne' hR.ne'
    linear_combination (1 + 1 / t) * (∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2) * e
  have h1 : ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
      (cutSeq d R b (m + 1) - cutSeq d R b m) ^ 2 ≤
      ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R), oscTKinW d R t b (m : ZMod (d * d)) :=
    Finset.sum_le_sum hstep
  have h2 : ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R), oscTKinW d R t b (m : ZMod (d * d)) ≤
      ∑ j : ZMod (d * d), oscTKinW d R t b j :=
    sum_Icc_intCast_le hM (oscTKinW d R t b) (fun j => oscT_kinW_nonneg (R := R) ht b j)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hdR.le
  rw [hfin] at h3
  exact h3

/-! ### Potential estimate -/

/-- The sine bound in polynomial form. -/
theorem oscT_sine_poly {a D r S V R w : ℝ} (hDa : D * a = 2 * π * r) (hw : D * w = 1)
    (hq : a ^ 2 - a ^ 4 * (5 / 48) ≤ 4 * S) (hV : V = 4 * D ^ 2 * S) (hrV : 16 * r ^ 2 ≤ V)
    (hr2 : r ^ 2 ≤ 4 * R ^ 2) :
    4 * π ^ 2 * r ^ 2 ≤ (1 + π ^ 4 * R ^ 2 * w ^ 2) * V := by
  have hq' : 48 * a ^ 2 - 5 * a ^ 4 ≤ 192 * S := by
    have h := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 48)
    have e : 48 * (a ^ 2 - a ^ 4 * (5 / 48)) = 48 * a ^ 2 - 5 * a ^ 4 := by ring
    rw [e] at h
    linarith
  have ha : a = 2 * π * r * w := by linear_combination w * hDa - a * hw
  have h1 : 48 * (D * a) ^ 2 - 5 * (D * a) ^ 2 * a ^ 2 ≤ 48 * V := by
    have := mul_le_mul_of_nonneg_left hq' (sq_nonneg D)
    rw [hV]
    linarith
  rw [hDa, ha] at h1
  have hV0 : 0 ≤ V := by
    have := sq_nonneg r
    linarith
  have h4 : 4 * r ^ 4 ≤ R ^ 2 * V := by
    have := mul_le_mul hr2 hrV (by positivity) (by positivity)
    linarith
  have h5 : π ^ 4 * w ^ 2 * (4 * r ^ 4) ≤ π ^ 4 * w ^ 2 * (R ^ 2 * V) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : 0 ≤ π ^ 4 * R ^ 2 * w ^ 2 * V := mul_nonneg (by positivity) hV0
  linarith

/-- The perturbation of the potential weight. -/
def oscTDelta (R : ℝ) (d : ℕ) : ℝ := π ^ 4 * R ^ 2 * (1 / (d : ℝ)) ^ 2

/-- `4π² r² ≤ (1 + δ) V_d` at the node `m` with `r = |m|/d < 2R`. -/
theorem oscT_sine_lower {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hRd4 : 4 * π * R ≤ d) {m : ℤ} (hm2 : 2 * |m| ≤ ((d * d : ℕ) : ℤ))
    (hr : |(m : ℝ)| / d < 2 * R) :
    4 * π ^ 2 * (|(m : ℝ)| / d) ^ 2 ≤ (1 + oscTDelta R d) * oscTPotW d (m : ZMod (d * d)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr0 : 0 ≤ |(m : ℝ)| / d := div_nonneg (abs_nonneg _) hdR.le
  have e1 : π * |(m : ℝ)| / (d : ℝ) ^ 2 = 2 * π * (|(m : ℝ)| / d) / d / 2 := by ring
  have hV : oscTPotW d (m : ZMod (d * d)) =
      4 * (d : ℝ) ^ 2 * Real.sin (2 * π * (|(m : ℝ)| / d) / d / 2) ^ 2 := by
    unfold oscTPotW
    rw [sin_sq_intCast d m, e1]
  have hnode : 16 * (|(m : ℝ)| / d) ^ 2 ≤ oscTPotW d (m : ZMod (d * d)) := by
    have h := node_potential_ge hd (m : ZMod (d * d))
    rw [radius_intCast hm2] at h
    exact h
  have ha0 : 0 ≤ 2 * π * (|(m : ℝ)| / d) / d := by positivity
  have ha1 : 2 * π * (|(m : ℝ)| / d) / d ≤ 1 := by
    rw [div_le_one hdR]
    have := mul_le_mul_of_nonneg_left hr.le Real.pi_pos.le
    linarith
  have ha : |2 * π * (|(m : ℝ)| / d) / d| ≤ 1 := by
    rw [abs_of_nonneg ha0]
    exact ha1
  have hq0 := sq_sub_quartic_le_four_sin_half_sq ha
  have hDa : (d : ℝ) * (2 * π * (|(m : ℝ)| / d) / d) = 2 * π * (|(m : ℝ)| / d) :=
    mul_div_cancel₀ _ hdR.ne'
  have hw : (d : ℝ) * (1 / d) = 1 := mul_one_div_cancel hdR.ne'
  have hr2 : (|(m : ℝ)| / d) ^ 2 ≤ 4 * R ^ 2 := by
    have := pow_le_pow_left₀ hr0 hr.le 2
    linarith
  have key := oscT_sine_poly hDa hw hq0 hV hnode hr2
  unfold oscTDelta
  exact key

theorem oscT_weight_le {r h : ℝ} (hh : 0 ≤ h) :
    4 * π ^ 2 * (r + 2 * h) ^ 2 ≤
      (1 + 2 * h) * (4 * π ^ 2 * r ^ 2) + (8 * π ^ 2 * h + 16 * π ^ 2 * h ^ 2) := by
  have h0 : 0 ≤ π ^ 2 * h * (r - 1) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg π) hh) (sq_nonneg _)
  nlinarith [h0]

/-- The error coefficient of the mass in the potential estimate, `8π² h + 16π² h²`. -/
def oscTErrN (d : ℕ) : ℝ := 8 * π ^ 2 * (1 / (d : ℝ)) + 16 * π ^ 2 * (1 / (d : ℝ)) ^ 2

/-- The relative error of the form, `2h + δ + 2hδ`. -/
def oscTErrF (R : ℝ) (d : ℕ) : ℝ :=
  2 * (1 / (d : ℝ)) + oscTDelta R d + 2 * (1 / (d : ℝ)) * oscTDelta R d

/-- The weight of the potential estimate, as a function on `ZMod (d * d)`. -/
def oscTPotF (d : ℕ) (R : ℝ) (b : EuclideanSpace ℝ (ZMod (d * d))) (j : ZMod (d * d)) : ℝ :=
  (1 + 2 * (1 / (d : ℝ))) * (1 + oscTDelta R d) * (oscTPotW d j * b j ^ 2) + oscTErrN d * b j ^ 2

theorem oscT_potF_nonneg {d : ℕ} {R : ℝ} (b : EuclideanSpace ℝ (ZMod (d * d)))
    (j : ZMod (d * d)) : 0 ≤ oscTPotF d R b j := by
  unfold oscTPotF oscTDelta oscTPotW oscTErrN
  positivity

theorem oscT_pot_step {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hRd4 : 4 * π * R ≤ d) (b : EuclideanSpace ℝ (ZMod (d * d))) {m : ℤ}
    (hm2 : 2 * |m| ≤ ((d * d : ℕ) : ℤ)) :
    cutSeq d R b m ^ 2 * (4 * π ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) ≤
      oscTPotF d R b (m : ZMod (d * d)) := by
  have hF0 := oscT_potF_nonneg (R := R) b (m : ZMod (d * d))
  by_cases hr : |(m : ℝ)| / d < 2 * R
  · have hh : (0 : ℝ) ≤ 1 / d := by positivity
    have hW0 : 0 ≤ 4 * π ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2 := by positivity
    have e : (|(m : ℝ)| + 2) / d = |(m : ℝ)| / d + 2 * (1 / d) := by ring
    have hW := oscT_weight_le (r := |(m : ℝ)| / d) hh
    rw [← e] at hW
    have hS := oscT_sine_lower hR hd hRd4 hm2 hr
    have hh2 : (0 : ℝ) ≤ 1 + 2 * (1 / d) := by positivity
    have hS2 := mul_le_mul_of_nonneg_left hS hh2
    have hW2 : 4 * π ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2 ≤
        (1 + 2 * (1 / (d : ℝ))) * (1 + oscTDelta R d) * oscTPotW d (m : ZMod (d * d)) +
          oscTErrN d := by
      unfold oscTErrN
      linarith
    have hc2 := oscT_cutSeq_sq_le (R := R) b m
    have h1 := mul_le_mul_of_nonneg_right hc2 hW0
    have h2 := mul_le_mul_of_nonneg_left hW2 (sq_nonneg (b (m : ZMod (d * d))))
    have e3 : b (m : ZMod (d * d)) ^ 2 * ((1 + 2 * (1 / (d : ℝ))) * (1 + oscTDelta R d) *
        oscTPotW d (m : ZMod (d * d)) + oscTErrN d) = oscTPotF d R b (m : ZMod (d * d)) := by
      unfold oscTPotF
      ring
    linarith
  · push_neg at hr
    have h0 : cutSeq d R b m = 0 := by
      unfold cutSeq
      rw [oscT_cutR_eq_zero hR hr, zero_mul]
    rw [h0]
    have e : (0 : ℝ) ^ 2 * (4 * π ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) = 0 := by ring
    rw [e]
    exact hF0

/-- **Potential estimate.** `h ∑_m c_m² 4π² ((|m|+2)/d)² ≤ (1+2h)(1+δ) Pot + (8π²h + 16π²h²) Mass`. -/
theorem oscT_potential_sum {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hRd4 : 4 * π * R ≤ d) (hM : 2 * cutM d R < d * d) (b : EuclideanSpace ℝ (ZMod (d * d))) :
    1 / (d : ℝ) * ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
        cutSeq d R b m ^ 2 * (4 * π ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) ≤
      (1 + 2 * (1 / (d : ℝ))) * (1 + oscTDelta R d) * oscTPot d b + oscTErrN d * oscTMass d b := by
  have h1 : ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
      cutSeq d R b m ^ 2 * (4 * π ^ 2 * ((|(m : ℝ)| + 2) / d) ^ 2) ≤
      ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R), oscTPotF d R b (m : ZMod (d * d)) :=
    Finset.sum_le_sum (fun m hm => oscT_pot_step hR hd hRd4 b (oscT_two_abs_le hM hm))
  have h2 : ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R), oscTPotF d R b (m : ZMod (d * d)) ≤
      ∑ j : ZMod (d * d), oscTPotF d R b j :=
    sum_Icc_intCast_le hM (oscTPotF d R b) (fun j => oscT_potF_nonneg b j)
  have h3 : 1 / (d : ℝ) * ∑ j : ZMod (d * d), oscTPotF d R b j =
      (1 + 2 * (1 / (d : ℝ))) * (1 + oscTDelta R d) * oscTPot d b +
        oscTErrN d * oscTMass d b := by
    unfold oscTPotF oscTPot oscTMass
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hd1 : (0 : ℝ) ≤ 1 / d := by positivity
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hd1
  linarith

/-! ### Mass estimate -/

theorem oscT_mass_step {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (b : EuclideanSpace ℝ (ZMod (d * d))) {m : ℤ} (hm : m ∈ centredWindow (d * d)) :
    b (m : ZMod (d * d)) ^ 2 ≤
      cutSeq d R b m ^ 2 + 1 / R ^ 2 * (oscTRad d (m : ZMod (d * d)) ^ 2 * b (m : ZMod (d * d)) ^ 2) := by
  by_cases h : |(m : ℝ)| / d ≤ R
  · have hc : cutSeq d R b m = b (m : ZMod (d * d)) := by
      unfold cutSeq
      rw [oscT_cutR_eq_one hR h, one_mul]
    rw [hc]
    have : 0 ≤ 1 / R ^ 2 * (oscTRad d (m : ZMod (d * d)) ^ 2 * b (m : ZMod (d * d)) ^ 2) := by
      positivity
    linarith
  · push_neg at h
    have hrad : oscTRad d (m : ZMod (d * d)) = |(m : ℝ)| / d :=
      radius_intCast (two_mul_abs_le_of_mem_centredWindow hm)
    rw [hrad]
    have h1 : R ^ 2 ≤ (|(m : ℝ)| / d) ^ 2 := pow_le_pow_left₀ hR.le h.le 2
    have h2 : 1 / R ^ 2 * R ^ 2 = 1 := one_div_mul_cancel (by positivity)
    have h3 : 1 / R ^ 2 * R ^ 2 ≤ 1 / R ^ 2 * (|(m : ℝ)| / d) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3' : 1 ≤ 1 / R ^ 2 * (|(m : ℝ)| / d) ^ 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3' (sq_nonneg (b (m : ZMod (d * d))))
    have h5 := sq_nonneg (cutSeq d R b m)
    linarith

theorem oscT_sum_cw_le {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (b : EuclideanSpace ℝ (ZMod (d * d))) :
    ∑ m ∈ centredWindow (d * d), cutSeq d R b m ^ 2 ≤
      ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R), cutSeq d R b m ^ 2 := by
  have h1 : ∑ m ∈ centredWindow (d * d) ∩ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
      cutSeq d R b m ^ 2 = ∑ m ∈ centredWindow (d * d), cutSeq d R b m ^ 2 := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro m hm hnot
    have hnI : m ∉ Finset.Icc (-(cutM d R : ℤ)) (cutM d R) :=
      fun hI => hnot (Finset.mem_inter.mpr ⟨hm, hI⟩)
    have hlarge : (cutM d R : ℤ) ≤ |m| + 2 := by
      by_contra hc
      push_neg at hc
      apply hnI
      rw [Finset.mem_Icc]
      constructor
      · linarith [neg_abs_le m]
      · linarith [le_abs_self m]
    have h0 : cutSeq d R b m = 0 := oscT_cutSeq_support hR hd b m hlarge
    simp [h0]
  rw [← h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro m _ _
  exact sq_nonneg _

/-- **Mass estimate.** `Mass − (1/R²)(formR/16) ≤ h ∑_m c_m²`. -/
theorem oscT_mass_sum {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (b : EuclideanSpace ℝ (ZMod (d * d))) :
    oscTMass d b - 1 / R ^ 2 * (formR d b / 16) ≤
      1 / (d : ℝ) * ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R), cutSeq d R b m ^ 2 := by
  have h1 : ∑ j : ZMod (d * d), b j ^ 2 =
      ∑ m ∈ centredWindow (d * d), b (m : ZMod (d * d)) ^ 2 :=
    sum_eq_sum_centredWindow (fun j => b j ^ 2)
  have h1' : ∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2 =
      ∑ m ∈ centredWindow (d * d), oscTRad d (m : ZMod (d * d)) ^ 2 * b (m : ZMod (d * d)) ^ 2 :=
    sum_eq_sum_centredWindow (fun j => oscTRad d j ^ 2 * b j ^ 2)
  have h2 : ∑ m ∈ centredWindow (d * d), b (m : ZMod (d * d)) ^ 2 ≤
      ∑ m ∈ centredWindow (d * d), (cutSeq d R b m ^ 2 +
        1 / R ^ 2 * (oscTRad d (m : ZMod (d * d)) ^ 2 * b (m : ZMod (d * d)) ^ 2)) :=
    Finset.sum_le_sum (fun m hm => oscT_mass_step hR hd b hm)
  have h3 : ∑ m ∈ centredWindow (d * d), (cutSeq d R b m ^ 2 +
        1 / R ^ 2 * (oscTRad d (m : ZMod (d * d)) ^ 2 * b (m : ZMod (d * d)) ^ 2)) =
      ∑ m ∈ centredWindow (d * d), cutSeq d R b m ^ 2 +
        1 / R ^ 2 * ∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1']
  have h4 := oscT_sum_cw_le hR hd b
  have h5 : oscTMom d b ≤ formR d b / 16 := oscT_mom_le hd b
  have hMom : oscTMom d b = 1 / (d : ℝ) * ∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2 := rfl
  have hS : ∑ j : ZMod (d * d), b j ^ 2 ≤
      ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R), cutSeq d R b m ^ 2 +
        1 / R ^ 2 * ∑ j : ZMod (d * d), oscTRad d j ^ 2 * b j ^ 2 := by
    rw [h1]
    linarith
  have hd1 : (0 : ℝ) ≤ 1 / d := by positivity
  have h6 := mul_le_mul_of_nonneg_left hS hd1
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 1 / R ^ 2)
  rw [hMom] at h7
  unfold oscTMass
  linarith

/-- The kinetic estimate with `t = 1`, in the form needed by the mass lower bound. -/
theorem oscT_div_eq_sq_mul {x : ℝ} (hx : x ≠ 0) (c S : ℝ) : c / x * S = c * (1 / x) ^ 2 * (x * S) := by
  have h : x * (1 / x) = 1 := mul_one_div_cancel hx
  linear_combination (-(c * S * (1 / x))) * h

theorem oscT_kinetic_one {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hRd : 2 ≤ R * d) (hM : 2 * cutM d R < d * d) (b : EuclideanSpace ℝ (ZMod (d * d))) :
    10 / (d : ℝ) * ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
        (cutSeq d R b (m + 1) - cutSeq d R b m) ^ 2 ≤ 25 * (1 / (d : ℝ)) ^ 2 * formR d b := by
  have hR0 : 0 < R := by linarith
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk0 := oscT_kinetic_sum hR0 (one_pos : (0 : ℝ) < 1) hd hRd hM b
  have e1 : (1 + 1 : ℝ) * oscTKin d b + (1 + 1 / 1) * (4 / R ^ 4) * oscTMom d b =
      2 * oscTKin d b + 2 * (4 / R ^ 4) * oscTMom d b := by ring
  have hk : (d : ℝ) * ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
      (cutSeq d R b (m + 1) - cutSeq d R b m) ^ 2 ≤
      2 * oscTKin d b + 2 * (4 / R ^ 4) * oscTMom d b := le_of_le_of_eq hk0 e1
  have hP0 := oscT_pot_nonneg d b
  have hFeq := oscT_formR_eq d b
  have hMF := oscT_mom_le hd b
  have hM0 := oscT_mom_nonneg d b
  have hR4 : 4 / R ^ 4 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ R ^ 4 := one_le_pow₀ hR
    linarith
  have hMF16 : 16 * oscTMom d b ≤ formR d b := by linarith
  have h1 : 4 / R ^ 4 * (16 * oscTMom d b) ≤ 4 * formR d b :=
    mul_le_mul hR4 hMF16 (mul_nonneg (by norm_num) hM0) (by norm_num)
  have hS : 2 * ((d : ℝ) * ∑ m ∈ Finset.Icc (-(cutM d R : ℤ)) (cutM d R),
      (cutSeq d R b (m + 1) - cutSeq d R b m) ^ 2) ≤ 5 * formR d b := by
    linarith
  rw [oscT_div_eq_sq_mul hdR.ne']
  have h2 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 10 * (1 / (d : ℝ)) ^ 2)
  linarith

/-! ### Assembly -/

theorem oscT_hasCompactSupport_sq {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x ^ 2) := by
  have h : HasCompactSupport (f * f) := hf.mul_right
  change HasCompactSupport (fun x => f x * f x) at h
  simpa only [pow_two] using h

/-- `oscContinuumForm u = ∫ u'² + ∫ 4π² x² u²` in the compactly supported `C¹` class. -/
theorem oscT_oscContinuumForm_split {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    oscContinuumForm u = (∫ x, deriv u x ^ 2) + ∫ x, 4 * Real.pi ^ 2 * x ^ 2 * u x ^ 2 := by
  have hD : Integrable (fun x => deriv u x ^ 2) :=
    (hu.continuous_deriv_one.pow 2).integrable_of_hasCompactSupport
      (oscT_hasCompactSupport_sq hs.deriv)
  have hP : Integrable (fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2 * u x ^ 2) := by
    have hc : Continuous (fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2 * u x ^ 2) := by
      have := hu.continuous
      fun_prop
    have hs2 : HasCompactSupport (fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2 * u x ^ 2) := by
      have h : HasCompactSupport
          ((fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2) * (fun x => u x ^ 2)) :=
        (oscT_hasCompactSupport_sq hs).mul_left
      exact h
    exact hc.integrable_of_hasCompactSupport hs2
  unfold oscContinuumForm
  exact integral_add hD hP

theorem oscT_coef_le {R : ℝ} (hR : 1 ≤ R) : (1 + R) * (4 / R ^ 4) ≤ 8 * (1 / R) := by
  have hR0 : 0 < R := by linarith
  have e1 : (1 + R) * (4 / R ^ 4) = (4 + 4 * R) / R ^ 4 := by ring
  have e2 : 8 * (1 / R) = 8 / R := by ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) hR0]
  have h1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have h2 : R * 1 ≤ R * R := mul_le_mul_of_nonneg_left hR hR0.le
  have h3 : R ^ 2 * 1 ≤ R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
  linarith

/-- **Upper bound for the transferred form.** -/
theorem oscT_upper {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 1 ≤ R) (hd : 0 < d) (hRd : 2 ≤ R * d)
    (hRd4 : 4 * π * R ≤ d) (hM : 2 * cutM d R < d * d) (b : EuclideanSpace ℝ (ZMod (d * d))) :
    oscContinuumForm (transferMap d R b) ≤
      formR d b + (2 * (1 / R) + oscTErrF R d) * formR d b + oscTErrN d * oscTMass d b := by
  have hR0 : 0 < R := by linarith
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [oscT_transferMap_apply,
    oscT_oscContinuumForm_split (contDiff_splineSum (d : ℝ) (cutM d R) (cutSeq d R b))
      (hasCompactSupport_splineSum hdR (cutM d R) (cutSeq d R b))]
  have hkin := splineSum_kinetic hdR (oscT_cutSeq_support hR0 hd b)
  have hpot := splineSum_potential hdR (cutM d R) (cutSeq d R b)
  have hks := oscT_kinetic_sum hR0 (one_div_pos.mpr hR0) hd hRd hM b
  rw [one_div_one_div] at hks
  have hps := oscT_potential_sum hR0 hd hRd4 hM b
  have hK0 := oscT_kin_nonneg d b
  have hP0 := oscT_pot_nonneg d b
  have hM0 := oscT_mom_nonneg d b
  have hMF := oscT_mom_le hd b
  have hFeq := oscT_formR_eq d b
  have hR1' : (0 : ℝ) ≤ 1 / R := (one_div_pos.mpr hR0).le
  have hMF16 : 16 * oscTMom d b ≤ formR d b := by linarith
  have hMom : (1 + R) * (4 / R ^ 4) * (16 * oscTMom d b) ≤ 8 * (1 / R) * formR d b :=
    mul_le_mul (oscT_coef_le hR) hMF16 (mul_nonneg (by norm_num) hM0) (mul_nonneg (by norm_num) hR1')
  have hδ0 : 0 ≤ oscTDelta R d := by
    unfold oscTDelta
    positivity
  have hE : oscTErrF R d =
      2 * (1 / (d : ℝ)) + oscTDelta R d + 2 * (1 / (d : ℝ)) * oscTDelta R d := rfl
  have hEK : 0 ≤ (2 * (1 / (d : ℝ)) + oscTDelta R d + 2 * (1 / (d : ℝ)) * oscTDelta R d) *
      oscTKin d b :=
    mul_nonneg (add_nonneg (add_nonneg (by positivity) hδ0) (mul_nonneg (by positivity) hδ0)) hK0
  have hRK : 0 ≤ 1 / R * oscTKin d b := mul_nonneg hR1' hK0
  have hRP : 0 ≤ 1 / R * oscTPot d b := mul_nonneg hR1' hP0
  rw [hE, hFeq]
  rw [hFeq] at hMom
  linarith

/-- **Lower bound for the transferred mass.** -/
theorem oscT_lower {d : ℕ} [NeZero (d * d)] {R : ℝ} (hR : 1 ≤ R) (hd : 0 < d) (hRd : 2 ≤ R * d)
    (hM : 2 * cutM d R < d * d) (b : EuclideanSpace ℝ (ZMod (d * d))) :
    oscTMass d b - (1 / R ^ 2 * (formR d b / 16) + 25 * (1 / (d : ℝ)) ^ 2 * formR d b) ≤
      ∫ x, (transferMap d R b x) ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlow := splineSum_sq_lower hdR (oscT_cutSeq_support hR0 hd b)
  have hmass := oscT_mass_sum hR0 hd b
  have hk1 := oscT_kinetic_one hR hd hRd hM b
  rw [oscT_transferMap_apply]
  linarith

/-- The size conditions on `d`: `2 M < d²` once `d ≥ 16 R` and `R ≥ 1`. -/
theorem oscT_cutM_lt {d : ℕ} {R : ℝ} (hR : 1 ≤ R) (hd16 : 16 * R ≤ (d : ℝ)) :
    2 * cutM d R < d * d := by
  have hR0 : 0 ≤ R := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR0) hd0)
  have h1 : 16 * R * (d : ℝ) ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_right hd16 hd0
  have h2 : 1 * (d : ℝ) ≤ R * d := mul_le_mul_of_nonneg_right hR hd0
  have hreal : ((2 * cutM d R : ℕ) : ℝ) < ((d * d : ℕ) : ℝ) := by
    unfold cutM
    push_cast
    linarith
  exact_mod_cast hreal

/-- The error terms are small: with `x = 1/d ≤ 1/16` and `800 R² x ≤ ε`. -/
theorem oscT_err_bounds {ε R x : ℝ} (hε : 0 < ε) (hR : 1 ≤ R) (hx0 : 0 < x) (hx1 : 16 * x ≤ 1)
    (hxε : 800 * R ^ 2 * x ≤ ε) :
    2 * x + π ^ 4 * R ^ 2 * x ^ 2 + 2 * x * (π ^ 4 * R ^ 2 * x ^ 2) ≤ ε / 2 ∧
      8 * π ^ 2 * x + 16 * π ^ 2 * x ^ 2 ≤ ε ∧ 25 * x ^ 2 ≤ ε / 2 := by
  have hπ2 : π ^ 2 ≤ 16 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    linarith
  have hπ4 : π ^ 4 ≤ 256 := by
    have h := pow_le_pow_left₀ (sq_nonneg π) hπ2 2
    linarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hx2 : x ^ 2 ≤ x / 16 := by
    have := mul_le_mul_of_nonneg_left hx1 hx0.le
    linarith
  have hRx : x ≤ R ^ 2 * x := by
    have := mul_le_mul_of_nonneg_right hR2 hx0.le
    linarith
  have hδ0 : 0 ≤ π ^ 4 * R ^ 2 * x ^ 2 := by positivity
  have hδ : π ^ 4 * R ^ 2 * x ^ 2 ≤ 16 * (R ^ 2 * x) := by
    have h1 : π ^ 4 * (R ^ 2 * x ^ 2) ≤ 256 * (R ^ 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_right hπ4 (by positivity)
    have h2 : R ^ 2 * x ^ 2 ≤ R ^ 2 * (x / 16) := mul_le_mul_of_nonneg_left hx2 (by positivity)
    linarith
  have h2x : 2 * x * (π ^ 4 * R ^ 2 * x ^ 2) ≤ 1 / 8 * (π ^ 4 * R ^ 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hδ0
  refine ⟨by linarith, ?_, by linarith⟩
  have h1 : π ^ 2 * x ≤ 16 * x := mul_le_mul_of_nonneg_right hπ2 hx0.le
  have h2 : π ^ 2 * x ^ 2 ≤ 16 * (x / 16) := mul_le_mul hπ2 hx2 (sq_nonneg x) (by norm_num)
  linarith

/-- **L4h2 by transfer.** Grid vectors transfer linearly to the continuum test class of L4f4, with relative
errors `ε` for large `d`: the named hypothesis `OscTransferHyp` holds. -/
theorem oscTransferHyp : OscTransferHyp := by
  unfold OscTransferHyp
  intro ε hε
  obtain ⟨R, hR1, hRε⟩ : ∃ R : ℝ, 1 ≤ R ∧ 4 ≤ R * ε := by
    refine ⟨max 1 (4 / ε), le_max_left _ _, ?_⟩
    have h := le_max_right 1 (4 / ε)
    rwa [div_le_iff₀ hε] at h
  refine ⟨⌈16 * R⌉₊ + ⌈800 * R ^ 2 / ε⌉₊, ?_⟩
  intro d _ hD
  have hR0 : 0 < R := by linarith
  have hD' : ((⌈16 * R⌉₊ : ℕ) : ℝ) + ((⌈800 * R ^ 2 / ε⌉₊ : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hD
  have hc1 : 16 * R ≤ ((⌈16 * R⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hc2 : 800 * R ^ 2 / ε ≤ ((⌈800 * R ^ 2 / ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hc1' : (0 : ℝ) ≤ ((⌈16 * R⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc2' : (0 : ℝ) ≤ ((⌈800 * R ^ 2 / ε⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd16 : 16 * R ≤ (d : ℝ) := by linarith
  have hdε : 800 * R ^ 2 / ε ≤ (d : ℝ) := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hd : 0 < d := by exact_mod_cast hdpos
  have hRd : 2 ≤ R * d := by
    have := mul_le_mul_of_nonneg_right hR1 hdpos.le
    linarith
  have hRd4 : 4 * π * R ≤ d := by
    have := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : (0 : ℝ) ≤ 4 * R)
    linarith
  have hM : 2 * cutM d R < d * d := oscT_cutM_lt hR1 hd16
  have hx0 : (0 : ℝ) < 1 / d := one_div_pos.mpr hdpos
  have hx1 : 16 * (1 / (d : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hdpos]
    linarith
  have hxε : 800 * R ^ 2 * (1 / (d : ℝ)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ hdpos]
    rw [div_le_iff₀ hε] at hdε
    linarith
  obtain ⟨hb1, hb2, hb3⟩ := oscT_err_bounds hε hR1 hx0 hx1 hxε
  have hEF : oscTErrF R d ≤ ε / 2 := hb1
  have hEN : oscTErrN d ≤ ε := hb2
  have hRinv : 1 / R ≤ ε / 4 := by
    rw [div_le_div_iff₀ hR0 (by norm_num)]
    linarith
  refine ⟨transferMap d R, fun b => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [oscT_transferMap_apply]
    exact contDiff_splineSum _ _ _
  · rw [oscT_transferMap_apply]
    exact hasCompactSupport_splineSum hdpos _ _
  · have hup := oscT_upper hR1 hd hRd hRd4 hM b
    have hF := oscT_formR_eq_inner d b
    have hN := oscT_mass_eq_norm d b
    have hF0 := oscT_formR_nonneg d b
    have hN0 := oscT_mass_nonneg d b
    have e : 1 / (d : ℝ) * (inner ℝ b (oscQR d b) + ε * (‖b‖ ^ 2 + inner ℝ b (oscQR d b))) =
        formR d b + ε * (oscTMass d b + formR d b) := by
      rw [hF, hN]
      ring
    have hE : 2 * (1 / R) + oscTErrF R d ≤ ε := by linarith
    have h1 := mul_le_mul_of_nonneg_right hE hF0
    have h2 := mul_le_mul_of_nonneg_right hEN hN0
    linarith
  · have hlo := oscT_lower hR1 hd hRd hM b
    have hF := oscT_formR_eq_inner d b
    have hN := oscT_mass_eq_norm d b
    have hF0 := oscT_formR_nonneg d b
    have hN0 := oscT_mass_nonneg d b
    have e : 1 / (d : ℝ) * (‖b‖ ^ 2 - ε * (‖b‖ ^ 2 + inner ℝ b (oscQR d b))) =
        oscTMass d b - ε * (oscTMass d b + formR d b) := by
      rw [hF, hN]
      ring
    have hRR : R ≤ R ^ 2 := by
      have := mul_le_mul_of_nonneg_left hR1 hR0.le
      linarith
    have hR2 : 1 / R ^ 2 ≤ 1 / R := one_div_le_one_div_of_le hR0 hRR
    have h1 : 1 / R ^ 2 * (formR d b / 16) ≤ ε / 4 * (formR d b / 16) :=
      mul_le_mul_of_nonneg_right (hR2.trans hRinv) (div_nonneg hF0 (by norm_num))
    have h2 : 25 * (1 / (d : ℝ)) ^ 2 * formR d b ≤ ε / 2 * formR d b :=
      mul_le_mul_of_nonneg_right hb3 hF0
    have h3 : 0 ≤ ε * formR d b := mul_nonneg hε.le hF0
    have h4 : 0 ≤ ε * oscTMass d b := mul_nonneg hε.le hN0
    linarith

end BLT

end

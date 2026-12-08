module

public import BLTAudit.OscillatorEigenvectorUncond
public import BLTAudit.QuasimodeZak
public import BLTAudit.ZakSupBound
public import BLTAudit.NonvanishFromApprox
public import BLTAudit.EnergyZakCoordinates
public import BLTAudit.SampledGram

@[expose] public section

/-!
# L6d. The uniform Zak approximation [HA] from the ground vector

`ZakApproxHyp C` (H10, the paper's (3.4)) asks, for large odd `d`, for a nonzero scalar `c_d` with
`‖c_d⁻¹ · d · zak g_d q r − F (r/d, (−q)/d)‖ ≤ C / d²` for all `q r`, where `g_d = groundC d` is the
positive unit ground vector of `G_N`, `N = d²` (H2), and `F = gaussZak`.

Proved here (`h = 1/d`, `v_d = quasiVR d` the periodized corrected Gaussian, `w_d = v_d / ‖v_d‖`):
* `isGround_groundR`: `g_d` is a ground state in the sense of D4c (`IsGround`);
* `quasiVR_norm_sq_le`: `‖v_d‖² ≤ K d` for `d ≥ 1` (`sampled_sq_le` of L4d3 with the Gaussian bound
  `quasiU_gauss_bound` of L3e6);
* `zakApprox_algebra`, `zakApprox_zak_const_mul`, `zakApprox_zak_remainder`: the algebra of the estimate,
  the linearity of `zak` in a scalar, and `‖zak (g_d − w_d) q r‖ ≤ ‖w_d − g_d‖` (L6b);
* `zak_approx`: `ZakApproxHyp C` for some `C`, i.e. **[HA] with no named hypothesis**. With
  `c_d = √d / (2^{1/4} ‖v_d‖)`, `c_d⁻¹ · d · zak g_d − F = 2^{1/4} (√d · zak v_d − 2^{−1/4} F) +
  2^{1/4} ‖v_d‖ √d · zak (g_d − w_d)`; the first term is `≤ 2^{1/4} C₁ h²` (L6c, `quasiV_zak_approx`), and
  the second is `≤ 2^{1/4} √K √d · √d · C₂ h⁴ = 2^{1/4} √K C₂ h³` (L6b, `quasiVR_norm_sq_le`, and
  `‖w_d − g_d‖ ≤ C₂ h⁴` from L5b4, `ground_approx_uncond`).

Not proved here: the consequences of [HA] ([HN], [HWpt], [HW] and `HermiteHyp` from [HV₂], which are
L7); nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- **L6d.** `g_d = groundR d` is a ground state in the sense of D4c. -/
theorem isGround_groundR (d : ℕ) [NeZero d] : IsGround (groundR d) := by
  refine ⟨groundR_sq_sum, fun u hu => ?_⟩
  have h := groundR_min u hu
  rw [energy_ofReal, energy_ofReal] at h
  exact h

/-- **L6d.** `‖v_d‖² ≤ K d` for the periodized corrected Gaussian `v_d = quasiVR d`. -/
theorem quasiVR_norm_sq_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) [NeZero (d * d)], 1 ≤ d → ‖quasiVR d‖ ^ 2 ≤ K * d := by
  obtain ⟨A, hA0, hA⟩ := quasiU_gauss_bound
  have hK : 0 ≤ sampledConst := by unfold sampledConst; positivity
  refine ⟨sampledConst * A ^ 2, mul_nonneg hK (sq_nonneg A), fun d _ hd => ?_⟩
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hh0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hh1 : 1 / (d : ℝ) ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hdR
      | exact (div_le_one hd0).mpr hdR
  have hs := sampled_sq_le hd hA0 (fun y => hA (1 / (d : ℝ)) y hh0 hh1)
  have hn : ‖quasiVR d‖ ^ 2 =
      ∑ j : ZMod (d * d), (∑' k : ℤ, quasiU (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d)) ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    rfl
  rw [hn]
  have hsum : ∑ j : ZMod (d * d), (∑' k : ℤ, quasiU (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d)) ^ 2 =
      (d : ℝ) * (1 / (d : ℝ) *
        ∑ j : ZMod (d * d), (∑' k : ℤ, quasiU (1 / (d : ℝ)) ((j.val : ℝ) / d + k * d)) ^ 2) := by
    rw [← mul_assoc, mul_one_div_cancel hd0.ne', one_mul]
  rw [hsum, mul_comm (sampledConst * A ^ 2) (d : ℝ)]
  exact mul_le_mul_of_nonneg_left hs hd0.le

/-- **L6d.** `zak` commutes with a scalar factor. -/
theorem zakApprox_zak_const_mul {d : ℕ} [NeZero d] (c : ℂ) (f : ZMod (d * d) → ℂ) (q r : ZMod d) :
    zak (fun j => c * f j) q r = c * zak f q r := by
  simp only [zak]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

/-- **L6d.** The algebra of the estimate: with `c = s / (a n)` and `d = s²`,
`c⁻¹ · d · (n⁻¹ W + E) − F = a (s W − a⁻¹ F) + a n s E`. -/
theorem zakApprox_algebra {a n s : ℝ} (ha : 0 < a) (hn : 0 < n) (hs : 0 < s) (W E F : ℂ) :
    ‖((s / (a * n) : ℝ) : ℂ)⁻¹ * (((s ^ 2 : ℝ) : ℂ) * (((n⁻¹ : ℝ) : ℂ) * W + E)) - F‖ ≤
      a * ‖(s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F‖ + a * n * s * ‖E‖ := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hn' : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have key : ((s / (a * n) : ℝ) : ℂ)⁻¹ * (((s ^ 2 : ℝ) : ℂ) * (((n⁻¹ : ℝ) : ℂ) * W + E)) - F =
      (a : ℂ) * ((s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F) + ((a * n * s : ℝ) : ℂ) * E := by
    push_cast
    field_simp
    ring
  rw [key]
  calc ‖(a : ℂ) * ((s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F) + ((a * n * s : ℝ) : ℂ) * E‖
      ≤ ‖(a : ℂ) * ((s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F)‖ + ‖((a * n * s : ℝ) : ℂ) * E‖ := norm_add_le _ _
    _ = a * ‖(s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F‖ + a * n * s * ‖E‖ := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha.le,
        Complex.norm_of_nonneg (mul_pos (mul_pos ha hn) hs).le]

/-- **L6d.** The Zak transform of `g_d − w_d` is bounded by `‖w_d − g_d‖` (L6b). -/
theorem zakApprox_zak_remainder (d : ℕ) [NeZero d] (q r : ZMod d) :
    ‖zak (fun j => (groundR d j : ℂ) - ((quasiWR d j : ℝ) : ℂ)) q r‖ ≤
      ‖quasiWR d - WithLp.toLp 2 (groundR d)‖ := by
  have h : ‖zak (fun j => (groundR d j : ℂ) - ((quasiWR d j : ℝ) : ℂ)) q r‖ ≤
      Real.sqrt (∑ j : ZMod (d * d), ‖(groundR d j : ℂ) - ((quasiWR d j : ℝ) : ℂ)‖ ^ 2) :=
    norm_zak_le _ q r
  have hsum : ∑ j : ZMod (d * d), ‖(groundR d j : ℂ) - ((quasiWR d j : ℝ) : ℂ)‖ ^ 2 =
      ‖quasiWR d - WithLp.toLp 2 (groundR d)‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
      PiLp.toLp_apply]
    ring
  rw [hsum, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- `w_d = ‖v_d‖⁻¹ v_d` entrywise, as complex numbers. -/
theorem zakApprox_quasiWR_entry (d : ℕ) [NeZero (d * d)] (j : ZMod (d * d)) :
    ((quasiWR d j : ℝ) : ℂ) = ((‖quasiVR d‖⁻¹ : ℝ) : ℂ) * quasiV d j := by
  have e : quasiWR d j = ‖quasiVR d‖⁻¹ * quasiVR d j := by
    first
      | rfl
      | simp only [quasiWR, PiLp.smul_apply, smul_eq_mul]
  rw [e]
  unfold quasiV
  rw [show quasiVR d j = periodize d (quasiU (1 / (d : ℝ))) j from rfl]
  push_cast
  ring

/-- `‖v_d‖ > 0`. -/
theorem zakApprox_norm_quasiVR_pos (d : ℕ) [NeZero (d * d)] : 0 < ‖quasiVR d‖ := by
  have h1 := quasiVR_pos d 0
  have h0 : quasiVR d 0 ^ 2 ≤ ‖quasiVR d‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    exact Finset.single_le_sum (f := fun i => quasiVR d i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ 0)
  by_contra hn
  have hz : ‖quasiVR d‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
  rw [hz] at h0
  have h2 := pow_pos h1 2
  linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

/-- **L6d**, [HA] with no named hypothesis: `ZakApproxHyp C` (H10) holds for some `C`. -/
theorem zak_approx : ∃ C : ℝ, ZakApproxHyp C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := quasiV_zak_approx
  obtain ⟨C₂, hC₂0, D₂, hD₂⟩ := ground_approx_uncond
  obtain ⟨K, hK0, hK⟩ := quasiVR_norm_sq_le
  refine ⟨2 * (C₁ + Real.sqrt K * C₂), ⟨⟨D₂, fun d _ hd hodd => ?_⟩⟩⟩
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := by linarith
  -- the ground vector is within `C₂ h⁴` of the normalized quasimode (L5b4)
  obtain ⟨-, hw, -⟩ := hD₂ d hodd hd (groundR d) (isGround_groundR d) (fun j => groundR_pos j)
  -- constants
  set n : ℝ := ‖quasiVR d‖ with hn_def
  have hn : 0 < n := zakApprox_norm_quasiVR_pos d
  set s : ℝ := Real.sqrt (d : ℝ) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hd0
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
  set a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha2 : a ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rw [Real.rpow_one] at h
    exact h
  have hnK : n ≤ Real.sqrt K * s := by
    have h1 : n ^ 2 ≤ K * d := hK d hd1
    have h2 : n = Real.sqrt (n ^ 2) := (Real.sqrt_sq hn.le).symm
    rw [h2, hs_def, ← Real.sqrt_mul hK0]
    exact Real.sqrt_le_sqrt h1
  refine ⟨((s / (a * n) : ℝ) : ℂ), ?_, fun q r => ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (div_pos hs (mul_pos ha hn)).ne'
  -- decompose `zak g_d = n⁻¹ zak v_d + zak (g_d − w_d)`
  set W : ℂ := zak (quasiV d) q r with hW
  set E : ℂ := zak (fun j => (groundR d j : ℂ) - ((quasiWR d j : ℝ) : ℂ)) q r with hE
  set F : ℂ := gaussZak ((r.val : ℝ) / (d : ℝ)) (((-q).val : ℝ) / (d : ℝ)) with hF
  have hdecomp : (d : ℂ) * zak (groundC d) q r =
      ((s ^ 2 : ℝ) : ℂ) * (((n⁻¹ : ℝ) : ℂ) * W + E) := by
    have h1 : zak (fun j => ((quasiWR d j : ℝ) : ℂ)) q r = ((n⁻¹ : ℝ) : ℂ) * W := by
      have hfun : (fun j => ((quasiWR d j : ℝ) : ℂ)) = fun j => ((n⁻¹ : ℝ) : ℂ) * quasiV d j :=
        funext (fun j => zakApprox_quasiWR_entry d j)
      rw [hfun, zakApprox_zak_const_mul]
    have h2 : zak (groundC d) q r = zak (fun j => ((quasiWR d j : ℝ) : ℂ)) q r + E := by
      have h3 := zak_sub (groundC d) (fun j => ((quasiWR d j : ℝ) : ℂ)) q r
      have h4 : (groundC d - fun j => ((quasiWR d j : ℝ) : ℂ)) =
          fun j => (groundR d j : ℂ) - ((quasiWR d j : ℝ) : ℂ) := rfl
      rw [h4] at h3
      rw [hE, h3]
      ring
    rw [h2, h1, hs2, Complex.ofReal_natCast]
  have hmain := zakApprox_algebra ha hn hs W E F
  rw [← hdecomp] at hmain
  -- the two terms
  have hT1 : ‖(s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F‖ ≤ C₁ * (1 / (d : ℝ)) ^ 2 := hC₁ d q r
  have hT2 : ‖E‖ ≤ C₂ * (1 / (d : ℝ)) ^ 4 :=
    le_trans (zakApprox_zak_remainder d q r) hw
  -- `a n s ‖E‖ ≤ a √K C₂ h²`
  have hh : 0 < 1 / (d : ℝ) := by positivity
  have hh1 : 1 / (d : ℝ) ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hdR
      | exact (div_le_one hd0).mpr hdR
  have hsh : s * s * (1 / (d : ℝ)) = 1 := by
    rw [← sq, hs2, mul_one_div_cancel hd0.ne']
  have hE2 : a * n * s * ‖E‖ ≤ a * (Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 2 := by
    have hE0 : 0 ≤ ‖E‖ := norm_nonneg _
    have hsK : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    calc a * n * s * ‖E‖ ≤ a * (Real.sqrt K * s) * s * (C₂ * (1 / (d : ℝ)) ^ 4) := by
          have := mul_le_mul hnK hT2 hE0 (mul_nonneg hsK hs.le)
          linarith [mul_le_mul_of_nonneg_left this (mul_nonneg ha.le hs.le)]
      _ = a * (Real.sqrt K * C₂) * (s * s * (1 / (d : ℝ))) * (1 / (d : ℝ)) ^ 3 := by ring
      _ = a * (Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 3 := by rw [hsh, mul_one]
      _ ≤ a * (Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 2 := by
          have h3 : (1 / (d : ℝ)) ^ 3 ≤ (1 / (d : ℝ)) ^ 2 := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (by positivity) hh1
          exact mul_le_mul_of_nonneg_left h3 (mul_nonneg ha.le (mul_nonneg hsK hC₂0))
  have hfin : ‖((s / (a * n) : ℝ) : ℂ)⁻¹ * ((d : ℂ) * zak (groundC d) q r) - F‖ ≤
      a * (C₁ + Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 2 := by
    have h1 : a * ‖(s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F‖ ≤ a * (C₁ * (1 / (d : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hT1 ha.le
    calc _ ≤ a * ‖(s : ℂ) * W - ((a⁻¹ : ℝ) : ℂ) * F‖ + a * n * s * ‖E‖ := hmain
      _ ≤ a * (C₁ * (1 / (d : ℝ)) ^ 2) + a * (Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 2 :=
          add_le_add h1 hE2
      _ = a * (C₁ + Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 2 := by ring
  have hC : 0 ≤ C₁ + Real.sqrt K * C₂ := add_nonneg hC₁0 (mul_nonneg (Real.sqrt_nonneg K) hC₂0)
  calc ‖((s / (a * n) : ℝ) : ℂ)⁻¹ * ((d : ℂ) * zak (groundC d) q r) - F‖
      ≤ a * (C₁ + Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 2 := hfin
    _ ≤ 2 * (C₁ + Real.sqrt K * C₂) * (1 / (d : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right ha2 hC
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = 2 * (C₁ + Real.sqrt K * C₂) / (d : ℝ) ^ 2 := by
        rw [div_pow, one_pow]
        ring

end BLT

module

public import BLTAudit.DualLowerBound
public import BLTAudit.LowerBoundArithmetic
public import BLTAudit.LowerBoundZak

@[expose] public section

/-!
# M10. Discharging [HLζ]

`ZakLowerBoundHyp` (H4, Theorem 4.1 of the paper for twisted unit arrays) with no named hypothesis:
for every `K` there are `C` and `D` such that for `d ≥ D` every twisted unit array `ζ` with
`zakEnergy d ζ ≤ K log d` satisfies `2π log d − 7π log log d − C ≤ zakEnergy d ζ`.

Proof: for large `d` (`log d > 16` and `5π² C₀ (log d)⁴ ≤ d`, with `C₀ = max K 1`), M2 gives
`S₀ = 10 #bad ≤ 5π² C₀ (log d)³ ≤ R_d = d / √(log d)`, M9 gives `2π log (R_d / S₀) ≤ (1 + (4π+1)/log d) A_d`,
and `lower_bound_arithmetic` (E5) turns this into the `7π log log d` bound with
`C = 2π log (5π² C₀) + (4π + 1) C₀`. Hence `LowerBoundHyp` ([HL]) by `lowerBound_of_zak` (H4).

Not proved here: [HU] for even `d` and the final assembly of Theorem 1.1 (section N); nothing toward
[HU] beyond what earlier sections prove.
-/

noncomputable section

open scoped Real

namespace BLT

/-- For large `x`: `log x > 16` and `5π² C₀ (log x)⁴ ≤ x`. -/
theorem dischargeHL_eventually (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ a : ℝ, ∀ x : ℝ, a ≤ x → 16 < Real.log x ∧ 5 * π ^ 2 * C₀ * Real.log x ^ 4 ≤ x := by
  have hk : 0 < 5 * π ^ 2 * C₀ := mul_pos (by positivity) hC₀
  have hc : 0 < 1 / (5 * π ^ 2 * C₀) := one_div_pos.mpr hk
  have h1 : ∀ᶠ x in Filter.atTop, (16 : ℝ) < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop 16
  have h2 : ∀ᶠ x in Filter.atTop, ‖Real.log x ^ 4‖ ≤ 1 / (5 * π ^ 2 * C₀) * ‖x‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := 4)).bound hc
  have h3 : ∀ᶠ x in Filter.atTop, (0 : ℝ) ≤ x := Filter.eventually_ge_atTop 0
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨hl, hb, hx0⟩ := ha x hx
  refine ⟨hl, ?_⟩
  have h4 : 0 ≤ Real.log x ^ 4 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h4, abs_of_nonneg hx0] at hb
  have hk' : 5 * π ^ 2 * C₀ ≠ 0 := hk.ne'
  calc 5 * π ^ 2 * C₀ * Real.log x ^ 4 ≤ 5 * π ^ 2 * C₀ * (1 / (5 * π ^ 2 * C₀) * x) :=
        mul_le_mul_of_nonneg_left hb hk.le
    _ = x := by field_simp

/-- `4η + 2π/d² < 2π` at `η = 1/log d` once `log d > 16`. -/
theorem dischargeHL_eta_small {d : ℕ} (hlog : 16 < Real.log d) :
    4 * (1 / Real.log d) + 2 * π / (d : ℝ) ^ 2 < 2 * π := by
  have hℓ0 : 0 < Real.log d := by linarith
  have hdR : (0 : ℝ) < d := by
    by_contra hc
    push_neg at hc
    have h0 : (d : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg d)
    rw [h0, Real.log_zero] at hlog
    linarith
  have hd17 : (17 : ℝ) < d := by
    have : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos hdR
    linarith
  have h1 : 1 / Real.log d ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hℓ0 (by norm_num)]; linarith
  have h5 : (2 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have h7 : 2 * π / (d : ℝ) ^ 2 ≤ 2 * π / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h5
  linarith [Real.pi_gt_three]

/-- **M10.** [HLζ] (`ZakLowerBoundHyp`, H4) with no named hypothesis: Theorem 4.1 for twisted unit
arrays, `2π log d − 7π log log d − C ≤ A_d` whenever `A_d ≤ K log d` and `d` is large. -/
theorem zakLowerBound : ZakLowerBoundHyp := by
  refine ⟨fun K => ?_⟩
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = max K 1 := ⟨_, rfl⟩
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀def]; exact le_max_right _ _
  have hKC : K ≤ C₀ := by rw [hC₀def]; exact le_max_left _ _
  have hC₀pos : 0 < C₀ := by linarith
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ, C₂ = 5 * π ^ 2 * C₀ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := dischargeHL_eventually C₀ hC₀pos
  refine ⟨2 * π * Real.log C₂ + (4 * π + 1) * C₀ + 0, ⌈max a 3⌉₊, fun d hd ζ hζ hA => ?_⟩
  have hdR : max a 3 ≤ (d : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hd)
  obtain ⟨hlog, hbig⟩ := ha d (le_trans (le_max_left _ _) hdR)
  have hd3 : (3 : ℝ) ≤ d := le_trans (le_max_right _ _) hdR
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hd0 : 0 < d := by omega
  have hℓ0 : 0 < Real.log d := by linarith
  have hℓ1 : 1 ≤ Real.log d := by linarith
  have hA' : zakEnergy d ζ ≤ C₀ * Real.log d :=
    le_trans hA (mul_le_mul_of_nonneg_right hKC hℓ0.le)
  have hS2 := ten_mul_card_bad_le hζ hd2 hA'
  obtain ⟨S₀, hS₀def⟩ : ∃ S₀ : ℝ, S₀ = 10 * ((badPlaquettes d ζ (1 / Real.log d)).card : ℝ) := ⟨_, rfl⟩
  have hS₀le : S₀ ≤ C₂ * Real.log d ^ 3 := by rw [hS₀def, hC₂def]; linarith
  -- `S₀ ≤ R_d`
  have hsq0 : 0 < Real.sqrt (Real.log d) := Real.sqrt_pos.mpr hℓ0
  have hsqle : Real.sqrt (Real.log d) ≤ Real.log d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hSR : S₀ ≤ (d : ℝ) / Real.sqrt (Real.log d) := by
    rw [le_div_iff₀ hsq0]
    have h1 : C₂ * Real.log d ^ 3 * Real.sqrt (Real.log d) ≤ C₂ * Real.log d ^ 3 * Real.log d :=
      mul_le_mul_of_nonneg_left hsqle (by
        rw [hC₂def]; exact mul_nonneg (mul_nonneg (by positivity) hC₀pos.le) (pow_nonneg hℓ0.le 3))
    have h2 : C₂ * Real.log d ^ 3 * Real.log d = 5 * π ^ 2 * C₀ * Real.log d ^ 4 := by
      rw [hC₂def]; ring
    have h3 : S₀ * Real.sqrt (Real.log d) ≤ C₂ * Real.log d ^ 3 * Real.sqrt (Real.log d) :=
      mul_le_mul_of_nonneg_right hS₀le hsq0.le
    linarith
  have hSR' : 10 * ((badPlaquettes d ζ (1 / Real.log d)).card : ℝ) ≤ (d : ℝ) / Real.sqrt (Real.log d) := by
    rw [← hS₀def]; exact hSR
  -- `S₀ > 0`
  have hBne := badPlaquettes_nonempty hζ hd0 (dischargeHL_eta_small hlog)
  have hS₀pos : 0 < S₀ := by
    rw [hS₀def]
    have : (0 : ℝ) < ((badPlaquettes d ζ (1 / Real.log d)).card : ℝ) := by exact_mod_cast hBne.card_pos
    linarith
  -- (L17) by duality and the final arithmetic
  have hT := two_pi_log_T_le_dual hζ hlog hSR'
  rw [← hS₀def] at hT
  have hC : (0 : ℝ) ≤ 4 * π + 1 := by positivity
  have hT' : 2 * π * Real.log ((d : ℝ) / Real.sqrt (Real.log d) / S₀) ≤
      (1 + (4 * π + 1) / Real.log d) * zakEnergy d ζ + 0 := by linarith
  have hfin := lower_bound_arithmetic (d : ℝ) (4 * π + 1) C₀ C₂ 0 (zakEnergy d ζ)
    ((d : ℝ) / Real.sqrt (Real.log d) / S₀) S₀ hd3 hC hT' rfl hS₀pos hS₀le hA'
  linarith

/-- **M10.** [HL] (`LowerBoundHyp`, the input of H3) with no named hypothesis. -/
theorem lowerBound_uncond : LowerBoundHyp :=
  lowerBound_of_zak zakLowerBound

end BLT

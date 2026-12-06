module

public import BLTAudit.Basic
public import BLTAudit.PolyGaussChain
public import BLTAudit.PolyGaussBound

@[expose] public section

/-!
# L3e3a. Gaussian-weighted second differences of polynomial–Gaussians

For `P : Polynomial ℝ`, `F = polyPhi P` (`F y = P(y) e^{−πy²}`, L3e1), `F₂ = polyPhi (polyChain P 2)` and
`F₄ = polyPhi (polyChain P 4)` (its second and fourth derivatives), this file proves, for `0 < h ≤ 1` and all `y`:

* `gauss_second_difference`: there is `C ≥ 0` with
  `|(F (y + h) + F (y − h) − 2 F y) / h² − F₂ y − h² F₄ y / 12| ≤ C h⁴ e^{−y²}`;
* `gauss_second_difference_coarse`: there is `C ≥ 0` with `|(F (y + h) + F (y − h) − 2 F y) / h² − F₂ y| ≤ C h² e^{−y²}`.

Route: `polyPhi_centred_difference` (L3e1, i.e. L3b) with the sixth-derivative bound `M = C e^{−y²}` on
`[y − h, y + h]` from `polyChain_gauss_bound` (L3e2), then division by `h²` (`abs_div_sq_sub_le`). The
item writes `h⁻² (…)`; here it is `(…) / h²`, the same number.

What this file does NOT prove: the potential expansion (L3e3b), the pointwise residual (L3e3c), or anything
about the finite operator `Q_d`; nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- Division of the centred-difference bound by `h²`. -/
theorem abs_div_sq_sub_le {A F₂ F₄ h B : ℝ} (hh : 0 < h)
    (key : |A - h ^ 2 * F₂ - h ^ 4 * F₄ / 12| ≤ B * h ^ 6 / 360) :
    |A / h ^ 2 - F₂ - h ^ 2 * F₄ / 12| ≤ B / 360 * h ^ 4 := by
  have hh2 : 0 < h ^ 2 := by positivity
  have hc : A / h ^ 2 * h ^ 2 = A := div_mul_cancel₀ A hh2.ne'
  have e : A / h ^ 2 - F₂ - h ^ 2 * F₄ / 12 = (A - h ^ 2 * F₂ - h ^ 4 * F₄ / 12) / h ^ 2 := by
    rw [eq_div_iff hh2.ne']
    linear_combination hc
  rw [e, abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
  calc |A - h ^ 2 * F₂ - h ^ 4 * F₄ / 12| ≤ B * h ^ 6 / 360 := key
    _ = B / 360 * h ^ 4 * h ^ 2 := by ring

/-- The second difference of `polyPhi P` from a Gaussian bound on its derivative chain. -/
theorem second_difference_of_chain_bound (P : Polynomial ℝ) {C : ℝ}
    (hC : ∀ k : ℕ, k ≤ 6 → ∀ y s : ℝ, |s| ≤ 1 →
      |polyPhi (polyChain P k) (y + s)| ≤ C * Real.exp (-y ^ 2))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (y : ℝ) :
    |(polyPhi P (y + h) + polyPhi P (y - h) - 2 * polyPhi P y) / h ^ 2
      - polyPhi (polyChain P 2) y - h ^ 2 * polyPhi (polyChain P 4) y / 12|
      ≤ C / 360 * h ^ 4 * Real.exp (-y ^ 2) := by
  have hM : ∀ t ∈ Set.Icc (y - h) (y + h),
      |polyPhi (polyChain P 6) t| ≤ C * Real.exp (-y ^ 2) := by
    intro t ht
    have hs : |t - y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have h6 := hC 6 le_rfl y (t - y) hs
    rwa [show y + (t - y) = t by ring] at h6
  have key := polyPhi_centred_difference P (x := y) hh.le hM
  have hfin := abs_div_sq_sub_le hh key
  calc _ ≤ C * Real.exp (-y ^ 2) / 360 * h ^ 4 := hfin
    _ = C / 360 * h ^ 4 * Real.exp (-y ^ 2) := by ring

/-- **L3e3a**, fine form: the second difference of `polyPhi P` is `F₂ + h² F₄ / 12` up to `C h⁴ e^{−y²}`. -/
theorem gauss_second_difference (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h y : ℝ, 0 < h → h ≤ 1 →
      |(polyPhi P (y + h) + polyPhi P (y - h) - 2 * polyPhi P y) / h ^ 2
        - polyPhi (polyChain P 2) y - h ^ 2 * polyPhi (polyChain P 4) y / 12|
        ≤ C * h ^ 4 * Real.exp (-y ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := polyChain_gauss_bound P
  exact ⟨C / 360, div_nonneg hC0 (by norm_num), fun h y hh hh1 =>
    second_difference_of_chain_bound P hC hh hh1 y⟩

/-- **L3e3a**, coarse form: the second difference of `polyPhi P` is `F₂` up to `C h² e^{−y²}`. -/
theorem gauss_second_difference_coarse (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h y : ℝ, 0 < h → h ≤ 1 →
      |(polyPhi P (y + h) + polyPhi P (y - h) - 2 * polyPhi P y) / h ^ 2
        - polyPhi (polyChain P 2) y| ≤ C * h ^ 2 * Real.exp (-y ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := polyChain_gauss_bound P
  refine ⟨C / 360 + C / 12, add_nonneg (div_nonneg hC0 (by norm_num)) (div_nonneg hC0 (by norm_num)),
    fun h y hh hh1 => ?_⟩
  have hfine := second_difference_of_chain_bound P hC hh hh1 y
  have h4 : |polyPhi (polyChain P 4) y| ≤ C * Real.exp (-y ^ 2) := by
    have h4' := hC 4 (by norm_num) y 0 (by simp)
    rwa [add_zero] at h4'
  have hE : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
  have h21 : h ^ 2 ≤ 1 := by nlinarith
  have h42 : h ^ 4 ≤ h ^ 2 := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h21)]
  have q : |h ^ 2 * polyPhi (polyChain P 4) y / 12| ≤ C / 12 * h ^ 2 * Real.exp (-y ^ 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    calc h ^ 2 * |polyPhi (polyChain P 4) y| / 12 ≤ h ^ 2 * (C * Real.exp (-y ^ 2)) / 12 := by
          gcongr
      _ = C / 12 * h ^ 2 * Real.exp (-y ^ 2) := by ring
  have p1 : C / 360 * h ^ 4 * Real.exp (-y ^ 2) ≤ C / 360 * h ^ 2 * Real.exp (-y ^ 2) := by
    have hc : 0 ≤ C / 360 := div_nonneg hC0 (by norm_num)
    have := mul_le_mul_of_nonneg_left h42 hc
    exact mul_le_mul_of_nonneg_right this hE.le
  obtain ⟨f1, f2⟩ := abs_le.mp hfine
  obtain ⟨g1, g2⟩ := abs_le.mp q
  rw [abs_le]
  constructor <;> linarith

end BLT

end

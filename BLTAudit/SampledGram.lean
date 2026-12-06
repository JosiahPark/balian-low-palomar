module

public import BLTAudit.Basic
public import BLTAudit.OscillatorOperator
public import BLTAudit.OscillatorGaussian
public import BLTAudit.PolyGaussChain
public import BLTAudit.PolyGaussBound
public import BLTAudit.GaussSecondDifference
public import BLTAudit.GaussPotential
public import BLTAudit.PeriodizationTail
public import BLTAudit.PeriodizedOperator
public import BLTAudit.SampledGaussSum
public import BLTAudit.OscillatorResidual

@[expose] public section

/-!
# L4d3. The sampled form of `α φ + β xφ`

With `h = 1/d`, `φ = oscPhi`, `xφ = oscPsi` (D1), `g = oscCombo α β = α φ + β xφ` (`α β : ℝ`), the periodizations
`S_d f j = periodize d f j` (L3d) as complex vectors on `ZMod (d * d)`, the sampled inner product
`⟨a, b⟩_d = h · ip a b` and `Q_d = oscQ d`, this file proves (`sampled_form_bound`)

  there is `C ≥ 0` with, for every `d ≥ 1` and all real `α, β`, `v = S_d g`,
  `|Re ⟨v, Q_d v⟩_d − (2π α Re ⟨v, S_d φ⟩_d + 6π β Re ⟨v, S_d (xφ)⟩_d)| ≤ C h² (α² + β²)`.

Route: `perOp_polyPhi_coarse` bounds `perOp d F − (−F″ + 4π² y² F)` by `C h² e^{−y²}` for `F = polyPhi P` (L3e3a coarse
form and L3e3b, order `h²`); with `oscPhi_eigen`, `oscPsi_eigen` (D1) this gives `combo_residual`:
`|perOp d g y − (2πα φ y + 6πβ xφ y)| ≤ C (|α| + |β|) h² e^{−y²}`. By `oscQ_periodize` (L3e4), `Q_d v` is the
periodization of `perOp d g`, so the difference above is `h ∑_j v_j r_j` with `r_j = ∑' k, comboResid (x_j + k d)`;
`abs_mean_mul_le` (Cauchy–Schwarz) and `sampled_sq_le` (from `sampled_gauss_sum`, L3e5) bound it.
New helpers: `polyPhi_X`, `polyPhi_chain_X_one`, `polyPhi_chain_X_two` (`xφ` as a polynomial chain), `abs_comb_le`,
`sq_tsum_le_of_gauss`, `sampled_sq_le`, `abs_mean_mul_le`.

What this file does NOT prove: the lower bounds of the sampled norms (L4d2), the upper bounds on eigenvalues (L4e), the
gap (L4h), and nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real

/-- `g = α φ + β xφ`. -/
def oscCombo (α β : ℝ) (y : ℝ) : ℝ := α * oscPhi y + β * oscPsi y

/-- The pointwise residual `perOp d g y − (2πα φ y + 6πβ xφ y)`. -/
def comboResid (d : ℕ) (α β y : ℝ) : ℝ :=
  perOp d (oscCombo α β) y - (2 * π * α * oscPhi y + 6 * π * β * oscPsi y)

theorem polyPhi_X : polyPhi Polynomial.X = oscPsi := by
  funext y
  simp only [polyPhi, Polynomial.eval_X, oscPsi]

theorem polyPhi_chain_X_one : polyPhi (polyChain Polynomial.X 1) = oscPsiD :=
  polyPhi_chain_succ_eq (k := 0) (f := oscPsi) (f' := oscPsiD)
    (by rw [polyChain_zero]; exact polyPhi_X) hasDerivAt_oscPsi

theorem polyPhi_chain_X_two : polyPhi (polyChain Polynomial.X 2) = oscPsiDD :=
  polyPhi_chain_succ_eq (k := 1) (f := oscPsiD) (f' := oscPsiDD) polyPhi_chain_X_one
    hasDerivAt_oscPsiD

/-- `perOp d F = −F″ + 4π² y² F + O(h² e^{−y²})` for `F = polyPhi P`, `h = 1/d`. -/
theorem perOp_polyPhi_coarse (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → ∀ y : ℝ,
      |perOp d (polyPhi P) y - (-polyPhi (polyChain P 2) y + 4 * π ^ 2 * y ^ 2 * polyPhi P y)|
        ≤ C * (1 / (d : ℝ)) ^ 2 * Real.exp (-y ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := gauss_second_difference_coarse P
  obtain ⟨C₂, hC₂0, hC₂⟩ := gauss_potential P
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun d hd y => ?_⟩
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hh : 0 < 1 / (d : ℝ) := div_pos one_pos hd0
  have hh1 : 1 / (d : ℝ) ≤ 1 := by
    first
      | exact (div_le_one₀ hd0).mpr hdR
      | exact (div_le_one hd0).mpr hdR
  have t1 := hC₁ (1 / (d : ℝ)) y hh hh1
  have t2 := (hC₂ (1 / (d : ℝ)) y hh hh1).2
  have e : ∀ X : ℝ, X / (1 / (d : ℝ)) ^ 2 = X * (d : ℝ) ^ 2 := fun X => by
    rw [one_div, inv_pow, div_inv_eq_mul]
  have hs : π * (1 / (d : ℝ)) * y = π * y / d := by ring
  have key : perOp d (polyPhi P) y - (-polyPhi (polyChain P 2) y + 4 * π ^ 2 * y ^ 2 * polyPhi P y) =
      -((polyPhi P (y + 1 / (d : ℝ)) + polyPhi P (y - 1 / (d : ℝ)) - 2 * polyPhi P y) / (1 / (d : ℝ)) ^ 2
        - polyPhi (polyChain P 2) y)
      + (4 / (1 / (d : ℝ)) ^ 2 * Real.sin (π * (1 / (d : ℝ)) * y) ^ 2 - 4 * π ^ 2 * y ^ 2) * polyPhi P y := by
    rw [e, e, hs]
    unfold perOp
    ring
  obtain ⟨a1, a2⟩ := abs_le.mp t1
  obtain ⟨b1, b2⟩ := abs_le.mp t2
  rw [key, abs_le]
  constructor <;> linarith

/-- `|α X + β Y| ≤ (M₁ + M₂)(|α| + |β|) E` when `|X| ≤ M₁ E`, `|Y| ≤ M₂ E`. -/
theorem abs_comb_le {α β X Y M₁ M₂ E : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE : 0 ≤ E)
    (hX : |X| ≤ M₁ * E) (hY : |Y| ≤ M₂ * E) : |α * X + β * Y| ≤ (M₁ + M₂) * (|α| + |β|) * E := by
  calc |α * X + β * Y| ≤ |α * X| + |β * Y| := abs_add_le _ _
    _ = |α| * |X| + |β| * |Y| := by rw [abs_mul, abs_mul]
    _ ≤ |α| * (M₁ * E) + |β| * (M₂ * E) :=
        add_le_add (mul_le_mul_of_nonneg_left hX (abs_nonneg _)) (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
    _ ≤ (M₁ + M₂) * (|α| + |β|) * E := by
        nlinarith [mul_nonneg (mul_nonneg (abs_nonneg α) hM₂) hE, mul_nonneg (mul_nonneg (abs_nonneg β) hM₁) hE]

/-- `|perOp d g y − (2πα φ y + 6πβ xφ y)| ≤ C (|α| + |β|) h² e^{−y²}`. -/
theorem combo_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → ∀ α β y : ℝ,
      |comboResid d α β y| ≤ C * (|α| + |β|) * (1 / (d : ℝ)) ^ 2 * Real.exp (-y ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := perOp_polyPhi_coarse 1
  obtain ⟨C₂, hC₂0, hC₂⟩ := perOp_polyPhi_coarse Polynomial.X
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun d hd α β y => ?_⟩
  have t1 := hC₁ d hd y
  rw [polyPhi_one, polyPhi_chain_one_two] at t1
  have t2 := hC₂ d hd y
  rw [polyPhi_X, polyPhi_chain_X_two] at t2
  have tX : |perOp d oscPhi y - 2 * π * oscPhi y| ≤ C₁ * (1 / (d : ℝ)) ^ 2 * Real.exp (-y ^ 2) := by
    rw [← oscPhi_eigen y]
    exact t1
  have tY : |perOp d oscPsi y - 6 * π * oscPsi y| ≤ C₂ * (1 / (d : ℝ)) ^ 2 * Real.exp (-y ^ 2) := by
    rw [← oscPsi_eigen y]
    exact t2
  have hr : comboResid d α β y =
      α * (perOp d oscPhi y - 2 * π * oscPhi y) + β * (perOp d oscPsi y - 6 * π * oscPsi y) := by
    unfold comboResid perOp oscCombo
    ring
  rw [hr]
  calc _ ≤ (C₁ * (1 / (d : ℝ)) ^ 2 + C₂ * (1 / (d : ℝ)) ^ 2) * (|α| + |β|) * Real.exp (-y ^ 2) :=
        abs_comb_le (mul_nonneg hC₁0 (sq_nonneg _)) (mul_nonneg hC₂0 (sq_nonneg _)) (Real.exp_pos _).le tX tY
    _ = (C₁ + C₂) * (|α| + |β|) * (1 / (d : ℝ)) ^ 2 * Real.exp (-y ^ 2) := by ring

/-- `(∑' g)² ≤ (∑' |g|)²` along `x_j + dℤ`, for Gaussian-dominated `g`. -/
theorem sq_tsum_le_of_gauss {d : ℕ} (hdR : (1 : ℝ) ≤ d) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ y, |g y| ≤ B * Real.exp (-y ^ 2)) (j : ZMod (d * d)) :
    (∑' k : ℤ, g ((j.val : ℝ) / d + k * d)) ^ 2 ≤ (∑' k : ℤ, |g ((j.val : ℝ) / d + k * d)|) ^ 2 := by
  have hs := summable_shift_of_gauss (g := fun y => |g y|) hdR hB (fun y => by simp only [abs_abs]; exact hg y)
    ((j.val : ℝ) / d)
  have H := norm_tsum_le_tsum_norm (f := fun k : ℤ => g ((j.val : ℝ) / d + k * d))
    (by simpa only [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at H
  have h0 := abs_nonneg (∑' k : ℤ, g ((j.val : ℝ) / d + k * d))
  nlinarith [mul_le_mul H H h0 (h0.trans H), sq_abs (∑' k : ℤ, g ((j.val : ℝ) / d + k * d))]

/-- `h ∑_j (∑' k, g (x_j + k d))² ≤ sampledConst · B²` for `|g| ≤ B e^{−y²}`. -/
theorem sampled_sq_le {d : ℕ} [NeZero (d * d)] (hd : 1 ≤ d) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ y, |g y| ≤ B * Real.exp (-y ^ 2)) :
    1 / (d : ℝ) * ∑ j : ZMod (d * d), (∑' k : ℤ, g ((j.val : ℝ) / d + k * d)) ^ 2 ≤ sampledConst * B ^ 2 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hw : 0 < 1 / (d : ℝ) := div_pos one_pos (by linarith)
  calc 1 / (d : ℝ) * ∑ j : ZMod (d * d), (∑' k : ℤ, g ((j.val : ℝ) / d + k * d)) ^ 2
      ≤ 1 / (d : ℝ) * ∑ j : ZMod (d * d), (∑' k : ℤ, |g ((j.val : ℝ) / d + k * d)|) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hw.le
        apply Finset.sum_le_sum
        intro j _
        exact sq_tsum_le_of_gauss hdR hB hg j
    _ ≤ sampledConst * B ^ 2 := sampled_gauss_sum hd hg

/-- Cauchy–Schwarz for weighted sums: `|w ∑ a r| ≤ M₁ M₂` when `w ∑ a² ≤ M₁²` and `w ∑ r² ≤ M₂²`. -/
theorem abs_mean_mul_le {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 ≤ w) (a r : ι → ℝ) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (h₁ : w * ∑ i, a i ^ 2 ≤ M₁ ^ 2) (h₂ : w * ∑ i, r i ^ 2 ≤ M₂ ^ 2) :
    |w * ∑ i, a i * r i| ≤ M₁ * M₂ := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a r
  have hR : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (r i))
  have h3 : (w * ∑ i, a i * r i) ^ 2 ≤ (M₁ * M₂) ^ 2 := by
    calc (w * ∑ i, a i * r i) ^ 2 = w ^ 2 * (∑ i, a i * r i) ^ 2 := by ring
      _ ≤ w ^ 2 * ((∑ i, a i ^ 2) * ∑ i, r i ^ 2) := mul_le_mul_of_nonneg_left cs (sq_nonneg w)
      _ = (w * ∑ i, a i ^ 2) * (w * ∑ i, r i ^ 2) := by ring
      _ ≤ M₁ ^ 2 * M₂ ^ 2 := mul_le_mul h₁ h₂ (mul_nonneg hw hR) (sq_nonneg _)
      _ = (M₁ * M₂) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h3 (mul_nonneg hM₁ hM₂)

/-- **L4d3.** `|Re ⟨v, Q_d v⟩_d − (2πα Re ⟨v, S_d φ⟩_d + 6πβ Re ⟨v, S_d (xφ)⟩_d)| ≤ C h² (α² + β²)`, `v = S_d (α φ + β xφ)`. -/
theorem sampled_form_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], 1 ≤ d → ∀ α β : ℝ,
      |1 / (d : ℝ) * (ip (fun j => ((periodize d (oscCombo α β) j : ℝ) : ℂ))
            (oscQ d (fun j => ((periodize d (oscCombo α β) j : ℝ) : ℂ)))).re
        - (2 * π * α * (1 / (d : ℝ) * (ip (fun j => ((periodize d (oscCombo α β) j : ℝ) : ℂ))
              (fun j => ((periodize d oscPhi j : ℝ) : ℂ))).re)
          + 6 * π * β * (1 / (d : ℝ) * (ip (fun j => ((periodize d (oscCombo α β) j : ℝ) : ℂ))
              (fun j => ((periodize d oscPsi j : ℝ) : ℂ))).re))|
        ≤ C * (1 / (d : ℝ)) ^ 2 * (α ^ 2 + β ^ 2) := by
  obtain ⟨Cr, hCr0, hCr⟩ := combo_residual
  obtain ⟨A₁, hA₁0, hA₁⟩ := polyPhi_abs_le 1
  obtain ⟨A₂, hA₂0, hA₂⟩ := polyPhi_abs_le Polynomial.X
  rw [polyPhi_one] at hA₁
  rw [polyPhi_X] at hA₂
  have hK : 0 ≤ sampledConst := by unfold sampledConst; positivity
  have hA : 0 ≤ A₁ + A₂ := add_nonneg hA₁0 hA₂0
  refine ⟨2 * sampledConst * (A₁ + A₂) * Cr,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hA) hCr0, ?_⟩
  intro d _ hd α β
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hw : 0 < 1 / (d : ℝ) := div_pos one_pos (by linarith)
  have hs0 : 0 ≤ |α| + |β| := add_nonneg (abs_nonneg α) (abs_nonneg β)
  have hg : ∀ y, |oscCombo α β y| ≤ (A₁ + A₂) * (|α| + |β|) * Real.exp (-y ^ 2) := fun y =>
    abs_comb_le hA₁0 hA₂0 (Real.exp_pos _).le (hA₁ y) (hA₂ y)
  have hr : ∀ y, |comboResid d α β y| ≤ Cr * (|α| + |β|) * (1 / (d : ℝ)) ^ 2 * Real.exp (-y ^ 2) :=
    hCr d hd α β
  have hBg : 0 ≤ (A₁ + A₂) * (|α| + |β|) := mul_nonneg hA hs0
  have hBr : 0 ≤ Cr * (|α| + |β|) * (1 / (d : ℝ)) ^ 2 := mul_nonneg (mul_nonneg hCr0 hs0) (sq_nonneg _)
  have hsg := summable_shift_of_gauss hdR hBg hg
  have hsφ := summable_shift_of_gauss hdR hA₁0 hA₁
  have hsψ := summable_shift_of_gauss hdR hA₂0 hA₂
  have hsr := summable_shift_of_gauss hdR hBr hr
  have hQ : oscQ d (fun j => ((periodize d (oscCombo α β) j : ℝ) : ℂ)) = fun j =>
      ((2 * π * α * periodize d oscPhi j + 6 * π * β * periodize d oscPsi j
        + ∑' k : ℤ, comboResid d α β ((j.val : ℝ) / d + k * d) : ℝ) : ℂ) := by
    funext j
    rw [oscQ_periodize hd _ hsg j]
    have hpt : ∀ y, perOp d (oscCombo α β) y =
        2 * π * α * oscPhi y + 6 * π * β * oscPsi y + comboResid d α β y := by
      intro y
      unfold comboResid
      ring
    simp only [hpt]
    exact congrArg (fun t : ℝ => (t : ℂ)) (((((hsφ ((j.val : ℝ) / d)).hasSum.mul_left (2 * π * α)).add
      ((hsψ ((j.val : ℝ) / d)).hasSum.mul_left (6 * π * β))).add (hsr ((j.val : ℝ) / d)).hasSum).tsum_eq)
  rw [hQ]
  simp only [ip, Complex.re_sum, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, neg_zero, mul_zero, zero_mul, sub_zero]
  have hsplit : ∑ j : ZMod (d * d), periodize d (oscCombo α β) j * (2 * π * α * periodize d oscPhi j
        + 6 * π * β * periodize d oscPsi j + ∑' k : ℤ, comboResid d α β ((j.val : ℝ) / d + k * d)) =
      2 * π * α * ∑ j : ZMod (d * d), periodize d (oscCombo α β) j * periodize d oscPhi j
        + 6 * π * β * ∑ j : ZMod (d * d), periodize d (oscCombo α β) j * periodize d oscPsi j
        + ∑ j : ZMod (d * d), periodize d (oscCombo α β) j *
            ∑' k : ℤ, comboResid d α β ((j.val : ℝ) / d + k * d) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit]
  have h₁ : 1 / (d : ℝ) * ∑ j : ZMod (d * d), periodize d (oscCombo α β) j ^ 2 ≤
      (Real.sqrt sampledConst * ((A₁ + A₂) * (|α| + |β|))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
    exact sampled_sq_le hd hBg hg
  have h₂ : 1 / (d : ℝ) * ∑ j : ZMod (d * d), (∑' k : ℤ, comboResid d α β ((j.val : ℝ) / d + k * d)) ^ 2 ≤
      (Real.sqrt sampledConst * (Cr * (|α| + |β|) * (1 / (d : ℝ)) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
    exact sampled_sq_le hd hBr hr
  have hsq : (|α| + |β|) ^ 2 ≤ 2 * (α ^ 2 + β ^ 2) := by
    nlinarith [sq_abs α, sq_abs β, sq_nonneg (|α| - |β|)]
  have hKK : Real.sqrt sampledConst * Real.sqrt sampledConst = sampledConst := Real.mul_self_sqrt hK
  have hP : 0 ≤ sampledConst * ((A₁ + A₂) * Cr * (1 / (d : ℝ)) ^ 2) :=
    mul_nonneg hK (mul_nonneg (mul_nonneg hA hCr0) (sq_nonneg _))
  calc _ = |1 / (d : ℝ) * ∑ j : ZMod (d * d), periodize d (oscCombo α β) j *
          ∑' k : ℤ, comboResid d α β ((j.val : ℝ) / d + k * d)| := by
        congr 1
        ring
    _ ≤ (Real.sqrt sampledConst * ((A₁ + A₂) * (|α| + |β|))) *
          (Real.sqrt sampledConst * (Cr * (|α| + |β|) * (1 / (d : ℝ)) ^ 2)) :=
        abs_mean_mul_le hw.le (periodize d (oscCombo α β))
          (fun j => ∑' k : ℤ, comboResid d α β ((j.val : ℝ) / d + k * d))
          (mul_nonneg (Real.sqrt_nonneg _) hBg) (mul_nonneg (Real.sqrt_nonneg _) hBr) h₁ h₂
    _ = (Real.sqrt sampledConst * Real.sqrt sampledConst) * ((A₁ + A₂) * Cr * (1 / (d : ℝ)) ^ 2) *
          (|α| + |β|) ^ 2 := by ring
    _ = sampledConst * ((A₁ + A₂) * Cr * (1 / (d : ℝ)) ^ 2) * (|α| + |β|) ^ 2 := by rw [hKK]
    _ ≤ sampledConst * ((A₁ + A₂) * Cr * (1 / (d : ℝ)) ^ 2) * (2 * (α ^ 2 + β ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq hP
    _ = 2 * sampledConst * (A₁ + A₂) * Cr * (1 / (d : ℝ)) ^ 2 * (α ^ 2 + β ^ 2) := by ring

end BLT

end

module

public import BLTAudit.Basic
public import BLTAudit.MinMaxSecond
public import BLTAudit.PeriodizeParity
public import BLTAudit.SampledNormLower
public import BLTAudit.SampledGram
public import BLTAudit.OscillatorReal

@[expose] public section

/-!
# L4e2. The upper bounds `λ₀,d ≤ 2π + C h²` and `λ₁,d ≤ 6π + C h²`

With `h = 1/d`, `oscQR d` the real operator `Q_d` (L4e1), `n = d²`, Mathlib's eigenvalues of `oscQR d` sorted decreasingly
(so `λ₀,d = μ ⟨n − 1, _⟩` and `λ₁,d = μ ⟨n − 2, _⟩`, as in L4c), and `perVec d f = (S_d f (j))_j` the periodization as a
real vector, this file proves:

* `perVec_combo`: `S_d (α φ + β xφ) = α S_d φ + β S_d (xφ)` (both series converge by L3d);
* `form_bound_inner`: L4d3 written with `⟪·, oscQR d ·⟫` and `⟪·, ·⟫` (L4e1);
* `lowest_upper_abstract`, `second_upper_abstract`: the arithmetic of min–max in any real inner product space;
* `lowest_upper` (`λ₀,d ≤ 2π + C h²` for `d ≥ 1`) and `second_upper` (`λ₁,d ≤ 6π + C h²` for `d ≥ psiThreshold`).

Route: L4c (`lowest_mul_norm_sq_le` with `S_d φ`; `second_le_of_two` on the span of `S_d φ` and `S_d (xφ)`), the exact
orthogonality `⟪S_d φ, S_d (xφ)⟫ = 0` (L4d1), the lower bounds `h ‖S_d φ‖² ≥ e^{−2π}` and `h ‖S_d (xφ)‖² ≥ (e^{−4π}/2)²` (L4d2),
which also give the linear independence, and the form bound of L4d3. The item asked for `C h`; the bound is `C h²`.

What this file does NOT prove: the lower bounds `λ₀,d → 2π`, `λ₁,d → 6π` (L4f, L4g) or the gap (L4h); nothing toward [HA],
[HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Real Finset

/-- The periodization `j ↦ S_d f (j)` as a real vector. -/
def perVec (d : ℕ) (f : ℝ → ℝ) : EuclideanSpace ℝ (ZMod (d * d)) := WithLp.toLp 2 (fun j => periodize d f j)

theorem perVec_apply (d : ℕ) (f : ℝ → ℝ) (j : ZMod (d * d)) : perVec d f j = periodize d f j := rfl

theorem finrank_oscR (d : ℕ) [NeZero (d * d)] :
    Module.finrank ℝ (EuclideanSpace ℝ (ZMod (d * d))) = d * d := by
  rw [finrank_euclideanSpace, ZMod.card]

theorem periodize_oscCombo {d : ℕ} (hd : 1 ≤ d) (α β : ℝ) (j : ZMod (d * d)) :
    periodize d (oscCombo α β) j = α * periodize d oscPhi j + β * periodize d oscPsi j := by
  obtain ⟨h1, -, -⟩ := periodize_tail_le hd zero_le_one oscPhi_bound j
  obtain ⟨h2, -, -⟩ := periodize_tail_le hd zero_le_one oscPsi_bound j
  unfold periodize oscCombo
  exact ((h1.hasSum.mul_left α).add (h2.hasSum.mul_left β)).tsum_eq

theorem perVec_combo {d : ℕ} (hd : 1 ≤ d) (α β : ℝ) :
    perVec d (oscCombo α β) = α • perVec d oscPhi + β • perVec d oscPsi := by
  refine PiLp.ext (fun j => ?_)
  simp only [perVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, periodize_oscCombo hd]

theorem inner_perVec (d : ℕ) [NeZero (d * d)] (f g : ℝ → ℝ) :
    inner ℝ (perVec d f) (perVec d g) = ∑ j : ZMod (d * d), periodize d f j * periodize d g j := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [RCLike.inner_apply, conj_trivial, perVec_apply]
  ring

/-- **L4d3** in the real inner product of `EuclideanSpace ℝ (ZMod (d * d))`. -/
theorem form_bound_inner :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], 1 ≤ d → ∀ α β : ℝ,
      1 / (d : ℝ) * inner ℝ (perVec d (oscCombo α β)) (oscQR d (perVec d (oscCombo α β))) ≤
        2 * π * α * (1 / (d : ℝ) * inner ℝ (perVec d (oscCombo α β)) (perVec d oscPhi))
          + 6 * π * β * (1 / (d : ℝ) * inner ℝ (perVec d (oscCombo α β)) (perVec d oscPsi))
          + C * (1 / (d : ℝ)) ^ 2 * (α ^ 2 + β ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := sampled_form_bound
  refine ⟨C, hC0, fun d _ hd α β => ?_⟩
  have h := hC d hd α β
  have e1 := re_ip_oscQ_eq_inner d (perVec d (oscCombo α β)) (perVec d (oscCombo α β))
  have e2 := re_ip_ofReal_eq_inner (perVec d (oscCombo α β)) (perVec d oscPhi)
  have e3 := re_ip_ofReal_eq_inner (perVec d (oscCombo α β)) (perVec d oscPsi)
  simp only [perVec_apply] at e1 e2 e3
  rw [e1, e2, e3] at h
  linarith [(abs_le.mp h).2]

/-- From `L m ≤ A m + E` and `m ≥ c > 0`: `L ≤ A + E / c`. -/
theorem le_add_div_of_mul_le {L A E c m : ℝ} (hc : 0 < c) (hm : c ≤ m) (hE : 0 ≤ E)
    (h : L * m ≤ A * m + E) : L ≤ A + E / c := by
  by_contra hlt
  push_neg at hlt
  have h1 : E / c < L - A := by linarith
  have h3 : E / c * c < (L - A) * c := mul_lt_mul_of_pos_right h1 hc
  have h4 : (L - A) * c ≤ (L - A) * m :=
    mul_le_mul_of_nonneg_left hm (by linarith [div_nonneg hE hc.le])
  have h5 : E / c * c = E := div_mul_cancel₀ E hc.ne'
  nlinarith

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E}

/-- The arithmetic for `λ₀`: a test vector `u` with `w ⟪u, T u⟫ ≤ 2π w ‖u‖² + K` and `w ‖u‖² ≥ c > 0`. -/
theorem lowest_upper_abstract {u : E} {L w K c : ℝ} (hw : 0 < w) (hc : 0 < c) (hK : 0 ≤ K)
    (hL : L * ‖u‖ ^ 2 ≤ inner ℝ u (T u))
    (hform : w * inner ℝ u (T u) ≤ 2 * π * (w * inner ℝ u u) + K)
    (hp : c ≤ w * inner ℝ u u) : L ≤ 2 * π + K / c := by
  rw [real_inner_self_eq_norm_sq] at hform hp
  refine le_add_div_of_mul_le hc hp hK ?_
  have := mul_le_mul_of_nonneg_left hL hw.le
  nlinarith

/-- The arithmetic for `λ₁`: `x = a u + b v ≠ 0` with `⟪u, v⟫ = 0`, `L ‖x‖² ≤ ⟪x, T x⟫` and the form bound. -/
theorem second_upper_abstract {u v x : E} {a b L w K c : ℝ} (hw : 0 < w) (hc : 0 < c) (hK : 0 ≤ K)
    (huv : inner ℝ u v = 0) (hx : x = a • u + b • v) (hx0 : x ≠ 0)
    (hL : L * ‖x‖ ^ 2 ≤ inner ℝ x (T x))
    (hform : w * inner ℝ x (T x) ≤
      2 * π * a * (w * inner ℝ x u) + 6 * π * b * (w * inner ℝ x v) + K * (a ^ 2 + b ^ 2))
    (hp : c ≤ w * inner ℝ u u) (hq : c ≤ w * inner ℝ v v) : L ≤ 6 * π + K / c := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hxu : inner ℝ x u = a * inner ℝ u u := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, hvu]
    ring
  have hxv : inner ℝ x v = b * inner ℝ v v := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, huv]
    ring
  have hxx : ‖x‖ ^ 2 = a ^ 2 * inner ℝ u u + b ^ 2 * inner ℝ v v := by
    rw [← real_inner_self_eq_norm_sq, hx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huv, hvu]
    ring
  have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  rw [hxu, hxv] at hform
  set p := w * inner ℝ u u with hpdef
  set q := w * inner ℝ v v with hqdef
  have hM : 0 < a ^ 2 * p + b ^ 2 * q := by
    have e : a ^ 2 * p + b ^ 2 * q = w * ‖x‖ ^ 2 := by rw [hxx, hpdef, hqdef]; ring
    rw [e]
    exact mul_pos hw hxpos
  have h1 : L * (a ^ 2 * p + b ^ 2 * q) ≤ w * inner ℝ x (T x) := by
    have e : L * (a ^ 2 * p + b ^ 2 * q) = w * (L * ‖x‖ ^ 2) := by rw [hxx, hpdef, hqdef]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hL hw.le
  have h2 : w * inner ℝ x (T x) ≤ 2 * π * a ^ 2 * p + 6 * π * b ^ 2 * q + K * (a ^ 2 + b ^ 2) := by
    have e : 2 * π * a * (w * (a * inner ℝ u u)) + 6 * π * b * (w * (b * inner ℝ v v)) +
        K * (a ^ 2 + b ^ 2) = 2 * π * a ^ 2 * p + 6 * π * b ^ 2 * q + K * (a ^ 2 + b ^ 2) := by
      rw [hpdef, hqdef]; ring
    linarith
  have ha : c * a ^ 2 ≤ p * a ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg a)
  have hb : c * b ^ 2 ≤ q * b ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg b)
  have hKc : K * (a ^ 2 + b ^ 2) ≤ K / c * (a ^ 2 * p + b ^ 2 * q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) hK]
  have hp0 : 0 ≤ p := le_trans hc.le hp
  have hpi : 2 * π * a ^ 2 * p ≤ 6 * π * a ^ 2 * p := by
    have : 0 ≤ π * (a ^ 2 * p) := mul_nonneg pi_pos.le (mul_nonneg (sq_nonneg a) hp0)
    nlinarith
  have hfin : L * (a ^ 2 * p + b ^ 2 * q) ≤ (6 * π + K / c) * (a ^ 2 * p + b ^ 2 * q) := by
    first
      | linarith
      | nlinarith
  exact le_of_mul_le_mul_right hfin hM

end Abstract

/-- The sampled square sum of a periodization is `h ⟪S_d f, S_d f⟫`. -/
theorem sampled_eq_inner (d : ℕ) [NeZero (d * d)] (f : ℝ → ℝ) :
    ∑ j : ZMod (d * d), periodize d f j ^ 2 = inner ℝ (perVec d f) (perVec d f) := by
  rw [inner_perVec]
  refine sum_congr rfl (fun j _ => ?_)
  ring

/-- **L4e2**, `λ₀`: `λ₀,d ≤ 2π + C h²` for every `d ≥ 1`. -/
theorem lowest_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], 1 ≤ d →
      (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) ⟨d * d - 1, by
        have := Nat.pos_of_ne_zero (NeZero.ne (d * d)); omega⟩ ≤ 2 * π + C * (1 / (d : ℝ)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := form_bound_inner
  have hc : 0 < Real.exp (-π) ^ 2 := by positivity
  refine ⟨C / Real.exp (-π) ^ 2, div_nonneg hC0 hc.le, fun d _ hd => ?_⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn1 : 1 ≤ d * d := Nat.pos_of_ne_zero (NeZero.ne (d * d))
  have hL := lowest_mul_norm_sq_le (oscQR_isSymmetric d) (finrank_oscR d) hn1 (perVec d oscPhi)
  have hc10 : oscCombo 1 0 = oscPhi := funext (fun y => by simp [oscCombo])
  have hform := hC d hd 1 0
  rw [hc10] at hform
  have e10 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  rw [e10] at hform
  have hp := sampled_norm_oscPhi_ge (d := d) hd
  rw [sampled_eq_inner] at hp
  have hK : 0 ≤ C * (1 / (d : ℝ)) ^ 2 := mul_nonneg hC0 (sq_nonneg _)
  have hform' : 1 / (d : ℝ) * inner ℝ (perVec d oscPhi) (oscQR d (perVec d oscPhi)) ≤
      2 * π * (1 / (d : ℝ) * inner ℝ (perVec d oscPhi) (perVec d oscPhi)) + C * (1 / (d : ℝ)) ^ 2 := by
    linarith
  have := lowest_upper_abstract (one_div_pos.mpr hdpos) hc hK hL hform' hp
  have e : C * (1 / (d : ℝ)) ^ 2 / Real.exp (-π) ^ 2 = C / Real.exp (-π) ^ 2 * (1 / (d : ℝ)) ^ 2 := by
    ring
  rw [e] at this
  exact this

/-- **L4e2**, `λ₁`: `λ₁,d ≤ 6π + C h²` for every `d ≥ psiThreshold`. -/
theorem second_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero (d * d)], psiThreshold ≤ d →
      (oscQR_isSymmetric d).eigenvalues (finrank_oscR d) ⟨d * d - 2, by
        have := Nat.pos_of_ne_zero (NeZero.ne (d * d)); omega⟩ ≤ 6 * π + C * (1 / (d : ℝ)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := form_bound_inner
  have hc : 0 < (Real.exp (-(4 * π)) / 2) ^ 2 := by positivity
  refine ⟨C / (Real.exp (-(4 * π)) / 2) ^ 2, div_nonneg hC0 hc.le, fun d _ hdT => ?_⟩
  have hd4 : 4 ≤ d := by
    unfold psiThreshold at hdT
    omega
  have hd : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmul := Nat.mul_le_mul (show 2 ≤ d by omega) (show 2 ≤ d by omega)
  have hn2 : 2 ≤ d * d := by omega
  -- the two test vectors
  have huv : inner ℝ (perVec d oscPhi) (perVec d oscPsi) = 0 := by
    rw [inner_perVec]
    exact sum_periodize_oscPhi_oscPsi (by omega)
  have hpφ := sampled_norm_oscPhi_ge (d := d) hd
  have hpψ := sampled_norm_oscPsi_ge (d := d) hdT
  rw [sampled_eq_inner] at hpφ hpψ
  have hcle : (Real.exp (-(4 * π)) / 2) ^ 2 ≤ Real.exp (-π) ^ 2 := by
    have h1 : Real.exp (-(4 * π)) ≤ Real.exp (-π) := Real.exp_le_exp.mpr (by linarith [pi_pos])
    have h2 : Real.exp (-(4 * π)) / 2 ≤ Real.exp (-π) := by linarith [Real.exp_pos (-(4 * π))]
    exact pow_le_pow_left₀ (by positivity) h2 2
  have hp : (Real.exp (-(4 * π)) / 2) ^ 2 ≤
      1 / (d : ℝ) * inner ℝ (perVec d oscPhi) (perVec d oscPhi) := le_trans hcle hpφ
  have hUU : 0 < inner ℝ (perVec d oscPhi) (perVec d oscPhi) := by
    have h0 : 0 < 1 / (d : ℝ) := one_div_pos.mpr hdpos
    have hc0 : 0 < Real.exp (-π) ^ 2 := pow_pos (Real.exp_pos _) 2
    nlinarith
  have hVV : 0 < inner ℝ (perVec d oscPsi) (perVec d oscPsi) := by
    have h0 : 0 < 1 / (d : ℝ) := one_div_pos.mpr hdpos
    nlinarith
  have hli : ∀ α β : ℝ, α • perVec d oscPhi + β • perVec d oscPsi = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have hu := congrArg (fun z => inner ℝ (perVec d oscPhi) z) h
    have hv := congrArg (fun z => inner ℝ (perVec d oscPsi) z) h
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at hu hv
    have hvu : inner ℝ (perVec d oscPsi) (perVec d oscPhi) = 0 := by rw [real_inner_comm]; exact huv
    rw [huv, mul_zero, add_zero] at hu
    rw [hvu, mul_zero, zero_add] at hv
    exact ⟨(mul_eq_zero.mp hu).resolve_right hUU.ne', (mul_eq_zero.mp hv).resolve_right hVV.ne'⟩
  obtain ⟨x, hx0, ⟨a, b, hx⟩, hL⟩ :=
    second_le_of_two (oscQR_isSymmetric d) (finrank_oscR d) hn2 (perVec d oscPhi) (perVec d oscPsi) hli
  have hform := hC d hd a b
  rw [perVec_combo hd, ← hx] at hform
  have hK : 0 ≤ C * (1 / (d : ℝ)) ^ 2 := mul_nonneg hC0 (sq_nonneg _)
  have hform' : 1 / (d : ℝ) * inner ℝ x (oscQR d x) ≤
      2 * π * a * (1 / (d : ℝ) * inner ℝ x (perVec d oscPhi))
        + 6 * π * b * (1 / (d : ℝ) * inner ℝ x (perVec d oscPsi))
        + C * (1 / (d : ℝ)) ^ 2 * (a ^ 2 + b ^ 2) := hform
  have := second_upper_abstract (one_div_pos.mpr hdpos) hc hK huv hx hx0 hL hform' hp hpψ
  have e : C * (1 / (d : ℝ)) ^ 2 / (Real.exp (-(4 * π)) / 2) ^ 2 =
      C / (Real.exp (-(4 * π)) / 2) ^ 2 * (1 / (d : ℝ)) ^ 2 := by
    ring
  rw [e] at this
  exact this

end BLT

end

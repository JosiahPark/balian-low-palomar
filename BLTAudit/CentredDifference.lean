module

public import BLTAudit.Basic

@[expose] public section

/-!
# L3b. The centred second difference to fourth order

For a function with six derivatives, the centred second difference reproduces `h² f″ + h⁴ f⁗ / 12`
up to an error `M h⁶ / 360`, where `M` bounds the sixth derivative on `[x − h, x + h]`
(the expansion behind (A5) of the paper). Proved here:

* `abs_le_of_hasDerivAt_pow_bound`: if `φ 0 = 0`, `φ` has derivative `φ'` everywhere and
  `|φ' t| ≤ C t^k` on `[0, h]`, then `|φ t| ≤ C / (k + 1) · t^(k+1)` on `[0, h]` (by monotonicity of
  `C/(k+1) t^(k+1) ∓ φ t`; no Taylor theorem is used);
* `centred_difference_of_hasDerivAt`: for a chain `F 0, …, F 6` with `F k′ = F (k + 1)` everywhere
  (`k < 6`) and `|F 6| ≤ M` on `[x − h, x + h]`, `0 ≤ h`,
  `|F 0 (x + h) + F 0 (x − h) − 2 F 0 x − h² F 2 x − h⁴ F 4 x / 12| ≤ M h⁶ / 360`
  (apply the first lemma six times to `g (t) = F 0 (x + t) + F 0 (x − t) − 2 F 0 x − t² F 2 x − t⁴ F 4 x / 12`,
  whose first five derivatives vanish at `0` and whose sixth is `F 6 (x + t) + F 6 (x − t)`);
* `centred_difference`: the statement of L3b, for `ContDiff ℝ 6 f` with `iteratedDeriv`.

The chain form is the one meant for L3e, where the derivatives of `φ` and `ψ` are explicit
(`OscillatorQuasimode`, L2c). What this file does NOT prove: any bound on the sixth derivatives of
`φ` or `ψ`, the expansion of the potential (L3c), the periodization (L3d) or the residual bound (L3e).
It proves nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1 of the paper.
-/

noncomputable section

open Set

namespace BLT

/-- If `φ 0 = 0` and `|φ' t| ≤ C t^k` on `[0, h]`, then `|φ t| ≤ C / (k + 1) · t^(k+1)` there. -/
theorem abs_le_of_hasDerivAt_pow_bound {φ φ' : ℝ → ℝ} {C h : ℝ} {k : ℕ}
    (hd : ∀ t, HasDerivAt φ (φ' t) t) (h0 : φ 0 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) h, |φ' t| ≤ C * t ^ k) :
    ∀ t ∈ Icc (0 : ℝ) h, |φ t| ≤ C / ((k : ℝ) + 1) * t ^ (k + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hP : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => C / ((k : ℝ) + 1) * s ^ (k + 1)) (C * t ^ k) t := by
    intro t
    have h1 := (hasDerivAt_pow (k + 1) t).const_mul (C / ((k : ℝ) + 1))
    convert h1 using 1
    first
      | (rw [Nat.add_sub_cancel]; push_cast; rw [← mul_assoc, div_mul_cancel₀ C hk])
      | (rw [Nat.add_sub_cancel]; push_cast; field_simp)
  intro t ht
  have h0h : (0 : ℝ) ∈ Icc (0 : ℝ) h := ⟨le_refl 0, ht.1.trans ht.2⟩
  have hint : interior (Icc (0 : ℝ) h) = Ioo 0 h := interior_Icc
  have hz : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (by omega)
  have key : ∀ σ : ℝ, |σ| ≤ 1 → σ * φ t ≤ C / ((k : ℝ) + 1) * t ^ (k + 1) := by
    intro σ hσ
    have hmono : MonotoneOn (fun s => C / ((k : ℝ) + 1) * s ^ (k + 1) - σ * φ s) (Icc 0 h) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => C * s ^ k - σ * φ' s)
        (convex_Icc 0 h) ?_ ?_ ?_
      · exact fun s _ => ((hP s).sub ((hd s).const_mul σ)).continuousAt.continuousWithinAt
      · intro s _
        exact ((hP s).sub ((hd s).const_mul σ)).hasDerivWithinAt
      · intro s hs
        rw [hint] at hs
        have hs' : s ∈ Icc (0 : ℝ) h := Ioo_subset_Icc_self hs
        have h1 := hb s hs'
        have h2 : σ * φ' s ≤ |φ' s| := by
          calc σ * φ' s ≤ |σ * φ' s| := le_abs_self _
            _ = |σ| * |φ' s| := abs_mul _ _
            _ ≤ 1 * |φ' s| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
            _ = |φ' s| := one_mul _
        show 0 ≤ C * s ^ k - σ * φ' s
        linarith
    have := hmono h0h ht ht.1
    simp only [h0, hz, mul_zero, sub_zero] at this
    linarith
  have hp := key 1 (by simp)
  have hm := key (-1) (by simp)
  rw [abs_le]
  constructor <;> linarith

/-- **L3b**, chain form: `|F₀(x+h) + F₀(x−h) − 2F₀(x) − h² F₂(x) − h⁴ F₄(x)/12| ≤ M h⁶/360`. -/
theorem centred_difference_of_hasDerivAt {F : ℕ → ℝ → ℝ} {x h M : ℝ} (hh : 0 ≤ h)
    (hF : ∀ k, k < 6 → ∀ t, HasDerivAt (F k) (F (k + 1) t) t)
    (hM : ∀ y ∈ Icc (x - h) (x + h), |F 6 y| ≤ M) :
    |F 0 (x + h) + F 0 (x - h) - 2 * F 0 x - h ^ 2 * F 2 x - h ^ 4 * F 4 x / 12| ≤
      M * h ^ 6 / 360 := by
  have hA : ∀ k, k < 6 → ∀ t, HasDerivAt (fun s => F k (x + s)) (F (k + 1) (x + t)) t :=
    fun k hk t => (hF k hk (x + t)).comp_const_add x t
  have hB : ∀ k, k < 6 → ∀ t, HasDerivAt (fun s => F k (x - s)) (-F (k + 1) (x - t)) t :=
    fun k hk t => (hF k hk (x - t)).comp_const_sub x t
  have d0 : ∀ t, HasDerivAt
      (fun s => F 0 (x + s) + F 0 (x - s) - 2 * F 0 x - s ^ 2 * F 2 x - s ^ 4 * F 4 x / 12)
      (F 1 (x + t) - F 1 (x - t) - 2 * t * F 2 x - t ^ 3 * F 4 x / 3) t := by
    intro t
    have e := ((((hA 0 (by norm_num) t).add (hB 0 (by norm_num) t)).sub_const (2 * F 0 x)).sub
      ((hasDerivAt_pow 2 t).mul_const (F 2 x))).sub
      (((hasDerivAt_pow 4 t).mul_const (F 4 x)).div_const 12)
    convert e using 1
    all_goals first
      | rfl
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; done)
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring1)
      | ring1
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; done)
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring1)
      | (norm_num; done)
      | (norm_num; ring1)
  have d1 : ∀ t, HasDerivAt
      (fun s => F 1 (x + s) - F 1 (x - s) - 2 * s * F 2 x - s ^ 3 * F 4 x / 3)
      (F 2 (x + t) + F 2 (x - t) - 2 * F 2 x - t ^ 2 * F 4 x) t := by
    intro t
    have e := (((hA 1 (by norm_num) t).sub (hB 1 (by norm_num) t)).sub
      (((hasDerivAt_id t).const_mul 2).mul_const (F 2 x))).sub
      (((hasDerivAt_pow 3 t).mul_const (F 4 x)).div_const 3)
    convert e using 1
    all_goals first
      | rfl
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; done)
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring1)
      | ring1
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; done)
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring1)
      | (norm_num; done)
      | (norm_num; ring1)
  have d2 : ∀ t, HasDerivAt
      (fun s => F 2 (x + s) + F 2 (x - s) - 2 * F 2 x - s ^ 2 * F 4 x)
      (F 3 (x + t) - F 3 (x - t) - 2 * t * F 4 x) t := by
    intro t
    have e := (((hA 2 (by norm_num) t).add (hB 2 (by norm_num) t)).sub_const (2 * F 2 x)).sub
      ((hasDerivAt_pow 2 t).mul_const (F 4 x))
    convert e using 1
    all_goals first
      | rfl
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; done)
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring1)
      | ring1
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; done)
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring1)
      | (norm_num; done)
      | (norm_num; ring1)
  have d3 : ∀ t, HasDerivAt
      (fun s => F 3 (x + s) - F 3 (x - s) - 2 * s * F 4 x)
      (F 4 (x + t) + F 4 (x - t) - 2 * F 4 x) t := by
    intro t
    have e := ((hA 3 (by norm_num) t).sub (hB 3 (by norm_num) t)).sub
      (((hasDerivAt_id t).const_mul 2).mul_const (F 4 x))
    convert e using 1
    all_goals first
      | rfl
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; done)
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring1)
      | ring1
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; done)
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring1)
      | (norm_num; done)
      | (norm_num; ring1)
  have d4 : ∀ t, HasDerivAt
      (fun s => F 4 (x + s) + F 4 (x - s) - 2 * F 4 x) (F 5 (x + t) - F 5 (x - t)) t := by
    intro t
    have e := ((hA 4 (by norm_num) t).add (hB 4 (by norm_num) t)).sub_const (2 * F 4 x)
    convert e using 1
    all_goals first
      | rfl
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; done)
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring1)
      | ring1
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; done)
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring1)
      | (norm_num; done)
      | (norm_num; ring1)
  have d5 : ∀ t, HasDerivAt
      (fun s => F 5 (x + s) - F 5 (x - s)) (F 6 (x + t) + F 6 (x - t)) t := by
    intro t
    have e := (hA 5 (by norm_num) t).sub (hB 5 (by norm_num) t)
    convert e using 1
    all_goals first
      | rfl
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; done)
      | (funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring1)
      | ring1
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; done)
      | (simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring1)
      | (norm_num; done)
      | (norm_num; ring1)
  have b6 : ∀ t ∈ Icc (0 : ℝ) h, |F 6 (x + t) + F 6 (x - t)| ≤ 2 * M * t ^ 0 := by
    intro t ht
    rw [pow_zero, mul_one]
    have h1 := hM (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hM (x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc |F 6 (x + t) + F 6 (x - t)| ≤ |F 6 (x + t)| + |F 6 (x - t)| := abs_add_le _ _
      _ ≤ 2 * M := by linarith
  have b5 := abs_le_of_hasDerivAt_pow_bound d5
    (by first | (simp only [add_zero, sub_zero]; ring1) | simp) b6
  have b4 := abs_le_of_hasDerivAt_pow_bound d4
    (by first | (simp only [add_zero, sub_zero]; ring1) | simp) b5
  have b3 := abs_le_of_hasDerivAt_pow_bound d3
    (by first | (simp only [add_zero, sub_zero, mul_zero, zero_mul]; ring1) | simp) b4
  have b2 := abs_le_of_hasDerivAt_pow_bound d2
    (by first | (simp only [add_zero, sub_zero]; ring1) | simp | (simp; ring1)) b3
  have b1 := abs_le_of_hasDerivAt_pow_bound d1
    (by first | (simp only [add_zero, sub_zero, mul_zero, zero_mul]; ring1) | simp |
      (simp; ring1)) b2
  have b0 := abs_le_of_hasDerivAt_pow_bound d0
    (by first | (simp only [add_zero, sub_zero]; ring1) | simp | (simp; ring1)) b1
  have fin := b0 h ⟨hh, le_refl h⟩
  refine fin.trans (le_of_eq ?_)
  first
    | (push_cast; ring1)
    | (norm_num; ring1)
    | (simp; ring1)
    | norm_num

/-- **L3b.** For `ContDiff ℝ 6 f` with `|f⁽⁶⁾| ≤ M` on `[x − h, x + h]` and `0 ≤ h`:
`|f (x + h) + f (x − h) − 2 f x − h² f″ x − h⁴ f⁗ x / 12| ≤ M h⁶ / 360`. -/
theorem centred_difference {f : ℝ → ℝ} {x h M : ℝ} (hf : ContDiff ℝ 6 f) (hh : 0 ≤ h)
    (hM : ∀ y ∈ Icc (x - h) (x + h), |iteratedDeriv 6 f y| ≤ M) :
    |f (x + h) + f (x - h) - 2 * f x - h ^ 2 * iteratedDeriv 2 f x -
        h ^ 4 * iteratedDeriv 4 f x / 12| ≤ M * h ^ 6 / 360 := by
  have hF : ∀ k, k < 6 → ∀ t,
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
    intro k hk t
    have hd : Differentiable ℝ (iteratedDeriv k f) :=
      hf.differentiable_iteratedDeriv k (by first | exact_mod_cast hk | simpa using hk)
    rw [iteratedDeriv_succ]
    exact (hd t).hasDerivAt
  have := centred_difference_of_hasDerivAt (F := fun k => iteratedDeriv k f) hh hF hM
  simpa only [iteratedDeriv_zero] using this

end BLT

end

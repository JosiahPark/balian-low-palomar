module

public import BLTAudit.OscillatorInnerLimit

@[expose] public section

/-!
# L4g3b. Sampled and integral inner products

A step function `x ↦ G (⌊x d⌋)` of a function `G` on `ZMod (d * d)` is `d`-periodic, so its integral over
the centred period `[−d/2, d/2)` equals its integral over `[0, d)`, which is `d²` cells of length `1/d`
(`stepInner_integral_period`). In particular
`∫ conj (oscCenteredStep b x) · oscCenteredStep c x = (1/d) ∑_j conj (b j) · c j`
(`osc_centered_step_inner`). For odd `d` the centred period cuts two cells at `±d/2`; they have the same
residue and together have length `1/d`, which periodicity takes care of. With L4g3a, the sampled inner
products of two families converge to `∫ conj (u) v` (`osc_sampled_inner_limit`).
-/

open MeasureTheory Filter Topology

namespace BLT

section Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The step function of `G` on the grid of mesh `1/d` is `d`-periodic. -/
theorem stepInner_periodic {d : ℕ} (G : ZMod (d * d) → E) :
    Function.Periodic (fun x : ℝ => G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d))) (d : ℝ) := by
  intro x
  have e : (x + (d : ℝ)) * (d : ℝ) = x * (d : ℝ) + (((d * d : ℕ) : ℤ) : ℝ) := by push_cast; ring
  simp only
  rw [e, Int.floor_add_intCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- On the cell `[k/d, (k+1)/d)` the step function of `G` is the constant `G k`. -/
theorem stepInner_cell {d : ℕ} (hd : 0 < d) (G : ZMod (d * d) → E) (k : ℕ) :
    ∫ x in ((k : ℝ) / d)..(((k : ℝ) + 1) / d), G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d)) =
      (1 / (d : ℝ)) • G (k : ZMod (d * d)) := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hle : (k : ℝ) / d ≤ ((k : ℝ) + 1) / d := div_le_div_of_nonneg_right (by linarith) hp.le
  rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ _ in Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d), G (k : ZMod (d * d)) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      have hf : ⌊x * (d : ℝ)⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
        ⟨by push_cast; exact (div_le_iff₀ hp).mp hx.1, by push_cast; exact (lt_div_iff₀ hp).mp hx.2⟩
      simp only [hf, Int.cast_natCast]
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ico_of_le hle]
      congr 1
      ring

/-- The step function of `G` is interval integrable on each cell. -/
theorem stepInner_cell_intervalIntegrable {d : ℕ} (hd : 0 < d) (G : ZMod (d * d) → E) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d))) volume
      ((k : ℝ) / d) (((k : ℝ) + 1) / d) := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hle : (k : ℝ) / d ≤ ((k : ℝ) + 1) / d := div_le_div_of_nonneg_right (by linarith) hp.le
  have hIco : IntegrableOn (fun x : ℝ => G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d)))
      (Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d)) volume := by
    have hc : IntegrableOn (fun _ : ℝ => G (k : ZMod (d * d)))
        (Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d)) volume := integrable_const _
    refine hc.congr_fun (fun x hx => ?_) measurableSet_Ico
    have hf : ⌊x * (d : ℝ)⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
      ⟨by push_cast; exact (div_le_iff₀ hp).mp hx.1, by push_cast; exact (lt_div_iff₀ hp).mp hx.2⟩
    simp only [hf, Int.cast_natCast]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  exact (integrableOn_Icc_iff_integrableOn_Ioc (ha := enorm_ne_top)).mp
    ((integrableOn_Icc_iff_integrableOn_Ico (hb := enorm_ne_top)).mpr hIco)

/-- A sum over `ZMod (d * d)` is the sum over `range (d * d)` of the values at the casts. -/
theorem stepInner_sum_zmod {d : ℕ} [NeZero (d * d)] (G : ZMod (d * d) → E) :
    ∑ j : ZMod (d * d), G j = ∑ k ∈ Finset.range (d * d), G (k : ZMod (d * d)) := by
  have hi : ∀ q : ZMod (d * d), q.val ∈ Finset.range (d * d) := fun q =>
    Finset.mem_range.mpr (ZMod.val_lt q)
  have hl : ∀ q : ZMod (d * d), ((q.val : ℕ) : ZMod (d * d)) = q := fun q => ZMod.natCast_zmod_val q
  have hv : ∀ k ∈ Finset.range (d * d), ((k : ℕ) : ZMod (d * d)).val = k := fun k hk =>
    ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
  exact Finset.sum_nbij' (fun q : ZMod (d * d) => q.val) (fun k : ℕ => (k : ZMod (d * d)))
    (fun q _ => hi q) (fun k _ => Finset.mem_univ _) (fun q _ => hl q) hv
    (fun q _ => congrArg G (hl q).symm)

/-- **The cell count.** Over the centred period `[−d/2, d/2]`, the step function of `G` on the grid of
mesh `1/d` integrates to `(1/d) ∑_j G j`. -/
theorem stepInner_integral_period {d : ℕ} [NeZero (d * d)] (hd : 0 < d) (G : ZMod (d * d) → E) :
    ∫ x in (-(d : ℝ) / 2)..((d : ℝ) / 2), G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d)) =
      (1 / (d : ℝ)) • ∑ j : ZMod (d * d), G j := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set f : ℝ → E := fun x => G ((⌊x * (d : ℝ)⌋ : ℤ) : ZMod (d * d)) with hf
  have hper := stepInner_periodic (d := d) G
  have e1 : (d : ℝ) / 2 = -(d : ℝ) / 2 + (d : ℝ) := by ring
  rw [e1, hper.intervalIntegral_add_eq (-(d : ℝ) / 2) 0, zero_add]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / d) (n := d * d) (fun k _ => by
      have := stepInner_cell_intervalIntegrable hd G k
      simpa [Nat.cast_succ] using this)
  have ha0 : ((0 : ℕ) : ℝ) / d = 0 := by simp
  have han : (((d * d : ℕ) : ℕ) : ℝ) / d = d := by
    push_cast
    field_simp
  simp only [ha0, han] at hsum
  rw [← hsum, stepInner_sum_zmod, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have := stepInner_cell hd G k
  simpa [Nat.cast_succ] using this

end Cells

/-- The centred product of two step functions is the indicator of the centred period. -/
theorem osc_centered_step_conj_mul_eq {d : ℕ} (b c : ZMod (d * d) → ℂ) :
    (fun x => starRingEnd ℂ (oscCenteredStep b x) * oscCenteredStep c x) =
      (Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2)).indicator
        (fun x => starRingEnd ℂ (oscPhysicalStep b x) * oscPhysicalStep c x) := by
  funext x
  by_cases hx : x ∈ Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2)
  · rw [Set.indicator_of_mem hx]
    simp only [oscCenteredStep, if_pos hx]
  · rw [Set.indicator_of_notMem hx]
    simp only [oscCenteredStep, if_neg hx, map_zero, zero_mul]

/-- An integral over `ℝ` of the indicator of the centred period is the interval integral. -/
theorem osc_integral_indicator_centered {d : ℕ} (F : ℝ → ℂ) :
    ∫ x, (Set.Ico (-(d : ℝ) / 2) ((d : ℝ) / 2)).indicator F x =
      ∫ x in (-(d : ℝ) / 2)..((d : ℝ) / 2), F x := by
  have hle : -(d : ℝ) / 2 ≤ (d : ℝ) / 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le hle]

/-- **L4g3b.** `∫ conj (oscCenteredStep b x) · oscCenteredStep c x = (1/d) ∑_j conj (b j) · c j`. -/
theorem osc_centered_step_inner {d : ℕ} [NeZero (d * d)] (hd : 0 < d) (b c : ZMod (d * d) → ℂ) :
    ∫ x, starRingEnd ℂ (oscCenteredStep b x) * oscCenteredStep c x =
      (1 / (d : ℝ)) • ∑ j : ZMod (d * d), starRingEnd ℂ (b j) * c j := by
  rw [osc_centered_step_conj_mul_eq, osc_integral_indicator_centered]
  exact stepInner_integral_period hd (fun j => starRingEnd ℂ (b j) * c j)

/-- **L4g3b with L4g3a.** If the centred step functions of two families converge in `L²` to `u` and
`v`, their sampled inner products `(1/d) ∑_j conj (b j) · c j` converge to `∫ conj (u) v`. -/
theorem osc_sampled_inner_limit (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)] (hd : ∀ n, 0 < d n)
    (b c : ∀ n, ZMod (d n * d n) → ℂ) {u v : ℝ → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hbu : Tendsto (fun n => ∫ x, ‖oscCenteredStep (b n) x - u x‖ ^ 2) atTop (𝓝 0))
    (hcv : Tendsto (fun n => ∫ x, ‖oscCenteredStep (c n) x - v x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (1 / (d n : ℝ)) • ∑ j : ZMod (d n * d n), starRingEnd ℂ (b n j) * c n j)
      atTop (𝓝 (∫ x, starRingEnd ℂ (u x) * v x)) :=
  (osc_centered_step_inner_limit d b c hu hv hbu hcv).congr
    (fun n => osc_centered_step_inner (hd n) (b n) (c n))

end BLT

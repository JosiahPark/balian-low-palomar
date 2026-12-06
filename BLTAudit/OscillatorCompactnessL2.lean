module

public import BLTAudit.OscillatorCompactness

@[expose] public section

/-!
# Uniform physical tails for the centered oscillator step functions

A common oscillator form bound controls both tails on the real line. Splitting
at zero accounts for residues shared by cells at opposite ends of the period.
Strong convergence in L² is the subsequent compactness step.
-/

open MeasureTheory
namespace BLT

/-- Each physical tail point is covered by one of two finite sets of far
grid cells. Residues are injective within either set, including for odd d. -/
theorem osc_centered_tail_cell_cover {d : ℕ} [NeZero (d*d)] (hd : 0 < d) (R : ℝ) :
    ∃ leftCells rightCells : Finset ℤ,
      (∀ t ∈ [leftCells, rightCells], Set.InjOn (fun k : ℤ => (k : ZMod (d*d))) (t : Set ℤ)) ∧
      (∀ k ∈ leftCells ∪ rightCells, let j := (k : ZMod (d*d))
        R ≤ min ((j.val:ℝ)/d) ((d:ℝ) - j.val/d)) ∧
      ∀ x ∈ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2), R + 1/(d:ℝ) ≤ |x| →
        ⌊x*(d:ℝ)⌋ ∈ (if x < 0 then leftCells else rightCells) := by
  classical
  let n : ℤ := (d*d : ℕ)
  let far (k : ℤ) : Prop :=
    let j := (k : ZMod (d*d))
    R ≤ min ((j.val:ℝ)/d) ((d:ℝ) - j.val/d)
  let neg := (Finset.Ico (-n) 0).filter far
  let pos := (Finset.Ico 0 n).filter far
  refine ⟨neg, pos, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · intro a ha b hb hab
      have ha' := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
      have he : a % n = b % n := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hab
      have h (z : ℤ) (hz : -n ≤ z ∧ z < 0) : z % n = z+n := by
        calc
          z % n = (z+n) % n := by simp
          _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h a ha', h b hb'] at he
      omega
    · intro a ha b hb hab
      have ha' := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
      have he : a % n = b % n := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hab
      simpa [Int.emod_eq_of_lt ha'.1 ha'.2, Int.emod_eq_of_lt hb'.1 hb'.2] using he
  · intro k hk
    rcases Finset.mem_union.mp hk with hk | hk <;> exact (Finset.mem_filter.mp hk).2
  · intro x hx hR
    have hp : (0:ℝ) < d := by exact_mod_cast hd
    have hn : (n:ℝ) = (d:ℝ)*d := by simp [n]
    have hfar : far ⌊x*(d:ℝ)⌋ :=
      (show R ≤ |x| - 1/(d:ℝ) by linarith).trans (osc_centered_cell_radius_le hd hx)
    split_ifs with hsign
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨Int.le_floor.mpr ?_, Int.floor_lt_zero.mpr
        (mul_neg_of_neg_of_pos hsign hp)⟩, hfar⟩
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hx.1 hp.le, sq_nonneg (d:ℝ)]
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (le_of_not_gt hsign) hp.le),
        Int.floor_lt.mpr ?_⟩, hfar⟩
      nlinarith [mul_lt_mul_of_pos_right hx.2 hp, sq_pos_of_pos hp]

/-- A form bound controls the full squared mass outside radius R, uniformly
over all positive grid sizes. Each half-period contributes at most one copy
of the sampled tail bound. -/
theorem osc_centered_physical_tail_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {R C : ℝ} (hR : 1 < R) (hC : oscForm d b ≤ C) :
    (∫ x in {x : ℝ | R ≤ |x|}, ‖oscCenteredStep b x‖^2) ≤ C / (8*(R-1)^2) := by
  classical
  let P := Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2)
  let T := {x : ℝ | R ≤ |x|}
  let A := T ∩ P
  let f := fun x : ℝ => ‖oscCenteredStep b x‖^2
  have hint : Integrable f volume :=
    (osc_centered_step_memLp b).integrable_norm_pow (p := 2) (by decide)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hone : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hmesh : 1/(d:ℝ) ≤ 1 := (div_le_iff₀ hd').mpr (by simpa using hone)
  obtain ⟨leftCells, rightCells, hinj, hfar, hcover⟩ := osc_centered_tail_cell_cover hd (R-1)
  let cell (k : ℤ) := Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d)
  let S (k : ℤ) := cell k ∩ P
  have side (D : Set ℝ) (t : Finset ℤ) (ht : t ∈ [leftCells, rightCells])
      (hsub : D ⊆ A) (hidx : ∀ x ∈ D, ⌊x*(d:ℝ)⌋ ∈ t) :
      (∫ x in D, f x) ≤ C/(16*(R-1)^2) := by
    have hUnion : D ⊆ ⋃ k ∈ t, S k := by
      intro x hx
      apply Set.mem_iUnion.mpr
      refine ⟨⌊x*(d:ℝ)⌋, Set.mem_iUnion.mpr ⟨hidx x hx, ?_, (hsub hx).2⟩⟩
      exact ⟨(div_le_iff₀ hd').mpr (Int.floor_le _),
        (lt_div_iff₀ hd').mpr (Int.lt_floor_add_one _)⟩
    have incl : t ⊆ leftCells ∪ rightCells := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    exact (setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.EventuallySubset.of_subset hUnion)).trans
      (osc_centered_tail_selection_le hd b t S (sub_pos.mpr hR) hC
        (fun _ _ => measurableSet_Ico.inter measurableSet_Ico)
        (fun _ _ => Set.inter_subset_left) (fun _ _ => Set.inter_subset_right)
        (hinj t ht) (fun k hk => hfar k (incl hk)))
  have idx (x : ℝ) (hx : x ∈ A) := hcover x hx.2
    (show R - 1 + 1/(d:ℝ) ≤ |x| from by have h : R ≤ |x| := hx.1; linarith)
  have hl := side (A ∩ Set.Iio 0) leftCells (by simp) Set.inter_subset_left
    (fun x hx => by simpa [show x < 0 from hx.2] using idx x hx.1)
  have hr := side (A \ Set.Iio 0) rightCells (by simp) Set.sdiff_subset
    (fun x hx => by simpa [show ¬ x < 0 from hx.2] using idx x hx.1)
  change (∫ x in T, f x) ≤ _
  have hT : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := A) hT Set.inter_subset_left
    (by
      intro x hx
      have hout : x ∉ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2) := fun hp => hx.2 ⟨hx.1, hp⟩
      have hzero : oscCenteredStep b x = 0 := by
        unfold oscCenteredStep
        exact ite_eq_right hout
      change ‖oscCenteredStep b x‖^2 = 0
      simp [hzero])]
  rw [← integral_inter_add_sdiff (t := Set.Iio 0) measurableSet_Iio hint.integrableOn]
  calc
    _ ≤ _ := add_le_add hl hr
    _ = _ := by field_simp [ne_of_gt (sub_pos.mpr hR)] <;> ring

end BLT

module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import BLTAudit.OscillatorTail
public import BLTAudit.InterpolationIdentities

@[expose] public section

/-!
# Uniform tail and interpolation estimates for L4g

A form bound controls the sampled mass outside radius R by C/(16 R²),
and controls the squared error of the piecewise linear interpolant relative
to the left-endpoint step function by C h²/3. Both estimates are uniform
in the grid size. Extracting a strongly convergent subsequence on the line,
identifying its weak derivative and proving the form liminf remain open.
-/

open Finset MeasureTheory
namespace BLT

/-- Uniform tightness estimate for the sampled mass on the centered grid. -/
theorem osc_sampled_tail_mass_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {R C : ℝ} (hR : 0 < R) (hC : oscForm d b ≤ C) :
    (1/(d : ℝ)) * ∑ j : ZMod (d*d),
      (if R ≤ min ((j.val : ℝ)/d) ((d : ℝ) - j.val/d) then ‖b j‖^2 else 0)
      ≤ C / (16 * R^2) := by
  let ρ (j : ZMod (d*d)) : ℝ := min ((j.val : ℝ)/d) ((d : ℝ) - j.val/d)
  let m (j : ZMod (d*d)) : ℝ := if R ≤ ρ j then ‖b j‖^2 else 0
  change (1/(d : ℝ)) * ∑ j, m j ≤ _
  have pt (j : ZMod (d*d)) : R^2 * m j ≤ ρ j ^ 2 * ‖b j‖^2 := by
    by_cases hj : R ≤ ρ j
    · simp only [m, if_pos hj]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hj 2) (sq_nonneg _)
    · simp only [m, if_neg hj, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => pt j)
  rw [← Finset.mul_sum] at hsum
  have hm := (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1/(d : ℝ))).trans
    (moment_le_oscForm hd b)
  apply (le_div_iff₀ (by positivity : 0 < 16*R^2)).mpr
  calc
    _ = 16 * ((1/(d : ℝ)) * (R^2 * ∑ j, m j)) := by ring
    _ ≤ 16 * (oscForm d b / 16) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = oscForm d b := by ring
    _ ≤ C := hC

/-- Under bounded form energy the squared interpolation error is O(h²). -/
theorem osc_interpolation_error_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {C : ℝ} (hC : oscForm d b ≤ C) :
    let h := 1/(d : ℝ)
    (∑ j, ∫ s in (0 : ℝ)..h, ‖cellI h (b j) (b (j+1)) s - b j‖^2) ≤ h^2/3*C := by
  dsimp only
  rw [sum_integral_cellI_sub (one_div_pos.mpr (Nat.cast_pos.mpr hd))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [one_div, inv_inv, norm_sub_rev] using (kinetic_le_oscForm b).trans hC

/-- A shift by k grid cells costs at most k² times the one-cell difference energy. -/
theorem cyclic_shift_sq_le {N : ℕ} [NeZero N] (b : ZMod N → ℂ) (k : ℕ) :
    ∑ j, ‖b j - b (j + k)‖^2 ≤
      (k : ℝ)^2 * ∑ j, ‖b j - b (j + 1)‖^2 := by
  let δ (j : ZMod N) := b j - b (j + 1)
  have point (j : ZMod N) :
      ‖b j - b (j + k)‖^2 ≤ (k : ℝ) * ∑ t ∈ range k, ‖δ (j + t)‖^2 := by
    have tel : ∑ t ∈ range k, δ (j + t) = b j - b (j + k) := by
      simpa only [δ, Nat.cast_zero, add_zero, Nat.cast_succ, add_assoc] using
        sum_range_sub' (fun t : ℕ => b (j + t)) k
    rw [← tel]
    calc
      _ ≤ (∑ t ∈ range k, ‖δ (j + t)‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := by simpa only [card_range] using
          (sq_sum_le_card_mul_sum_sq (s := range k) (f := fun t : ℕ => ‖δ (j+t)‖))
  calc
    _ ≤ ∑ j, (k : ℝ) * ∑ t ∈ range k, ‖δ (j+t)‖^2 := sum_le_sum fun j _ => point j
    _ = (k : ℝ) * ∑ t ∈ range k, ∑ j : ZMod N, ‖δ (j+t)‖^2 := by
      rw [← mul_sum, sum_comm]
    _ = _ := by
      have shift (t : ℕ) : (∑ j : ZMod N, ‖δ (j+t)‖^2) = ∑ j, ‖δ j‖^2 :=
        Fintype.sum_equiv (Equiv.addRight (t : ZMod N)) _ _ fun _ => rfl
      simp only [shift, sum_const, card_range, nsmul_eq_mul, δ]
      ring

/-- On a grid of spacing 1/d, the squared sampled L² change under a displacement
k/d is bounded by (k/d)² times the oscillator form bound. -/
theorem osc_grid_translate_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (k : ℕ) {C : ℝ} (hC : oscForm d b ≤ C) :
    (1/(d : ℝ)) * ∑ j, ‖b j - b (j+k)‖^2 ≤ ((k : ℝ)/d)^2 * C := by
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hkin := (kinetic_le_oscForm b).trans hC
  rw [← Finset.mul_sum] at hkin
  calc
    _ ≤ (1/(d : ℝ)) * ((k : ℝ)^2 * ∑ j, ‖b j - b (j+1)‖^2) :=
      mul_le_mul_of_nonneg_left (cyclic_shift_sq_le b k) (by positivity)
    _ = ((k : ℝ)/d)^2 * (1/(d : ℝ) * ((d : ℝ)^2 * ∑ j, ‖b j - b (j+1)‖^2)) := by
      field_simp [hd'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkin (sq_nonneg _)

/-- A path of at most one period uses each edge at most once. -/
theorem cyclic_point_shift_sq_le {N : ℕ} [NeZero N] (b : ZMod N → ℂ)
    (j : ZMod N) (k : ℕ) (hk : k ≤ N) :
    ‖b j - b (j+k)‖^2 ≤ (k : ℝ) * ∑ i, ‖b i - b (i+1)‖^2 := by
  let δ (j : ZMod N) := b j - b (j + 1)
  have point :
      ‖b j - b (j + k)‖^2 ≤ (k : ℝ) * ∑ t ∈ range k, ‖δ (j + t)‖^2 := by
    have tel : ∑ t ∈ range k, δ (j + t) = b j - b (j + k) := by
      simpa only [δ, Nat.cast_zero, add_zero, Nat.cast_succ, add_assoc] using
        sum_range_sub' (fun t : ℕ => b (j + t)) k
    rw [← tel]
    calc
      _ ≤ (∑ t ∈ range k, ‖δ (j + t)‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := by simpa only [card_range] using
          (sq_sum_le_card_mul_sum_sq (s := range k) (f := fun t : ℕ => ‖δ (j+t)‖))
  apply point.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  have inj : Set.InjOn (fun t : ℕ => j + (t : ZMod N)) (range k) := by
    intro a ha b hb hab
    have eq := congrArg ZMod.val (add_left_cancel hab)
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hk),
      ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hk)] using eq
  rw [← sum_image inj (f := fun i => ‖δ i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

/-- A bounded oscillator form gives a uniform one-half Hölder estimate at grid nodes. -/
theorem osc_grid_point_shift_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (j : ZMod (d*d)) (k : ℕ) (hk : k ≤ d*d)
    {C : ℝ} (hC : oscForm d b ≤ C) :
    ‖b j - b (j+k)‖^2 ≤ ((k : ℝ)/d) * C := by
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hkin := (kinetic_le_oscForm b).trans hC
  rw [← Finset.mul_sum] at hkin
  calc
    _ ≤ _ := cyclic_point_shift_sq_le b j k hk
    _ = ((k : ℝ)/d) * (1/(d : ℝ) * ((d : ℝ)^2 * ∑ i, ‖b i - b (i+1)‖^2)) := by
      field_simp [hd'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkin (by positivity)

/-- Within a grid cell the affine interpolant has a squared increment bounded by
the physical separation times the uniform oscillator energy bound. -/
theorem osc_cell_increment_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (j : ZMod (d*d)) {C s t : ℝ}
    (hC : oscForm d b ≤ C) (hst : s ≤ t) (hlen : t - s ≤ 1 / (d : ℝ)) :
    ‖cellI (1/d) (b j) (b (j+1)) t - cellI (1/d) (b j) (b (j+1)) s‖^2
      ≤ (t-s) * C := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hstep := osc_grid_point_shift_le hd b j 1 (Nat.mul_pos hd hd) hC
  simp only [Nat.cast_one] at hstep
  let w := (t-s) * (d : ℝ)
  have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr hst) hd'.le
  have hw1 : w ≤ 1 := (le_div_iff₀ hd').mp hlen
  have hid : cellI (1/d) (b j) (b (j+1)) t - cellI (1/d) (b j) (b (j+1)) s =
      (w : ℂ) * (b (j+1) - b j) := by
    unfold cellI w
    push_cast
    simp only [div_div_eq_mul_div, div_one]
    ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, mul_pow,
    norm_sub_rev (b (j+1))]
  calc
    _ ≤ w * ‖b j - b (j+1)‖^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg hw (sub_nonneg.mpr hw1)]
    _ ≤ w * (1/(d : ℝ) * C) := mul_le_mul_of_nonneg_left hstep hw
    _ = _ := by dsimp [w]; field_simp [hd'.ne']

/-- Across cells, the two partial cells and the intervening grid path give a
uniform modulus in terms of physical distance. The path may cross the cyclic seam. -/
theorem osc_cross_cell_increment_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (j : ZMod (d*d)) (k : ℕ) (hk : k ≤ d*d)
    {C s t : ℝ} (hC : oscForm d b ≤ C)
    (hs : s ∈ Set.Icc 0 (1/(d:ℝ))) (ht : t ∈ Set.Icc 0 (1/(d:ℝ))) :
    let h := 1/(d:ℝ)
    let i := j + 1 + (k : ZMod (d*d))
    ‖cellI h (b j) (b (j+1)) s - cellI h (b i) (b (i+1)) t‖^2 ≤
      3 * ((h-s) + (k:ℝ)/d + t) * C := by
  dsimp only
  let h := 1/(d:ℝ)
  let i := j + 1 + (k : ZMod (d*d))
  let x := cellI h (b j) (b (j+1)) s
  let y := cellI h (b i) (b (i+1)) t
  have hh : h ≠ 0 := (one_div_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have ha := osc_cell_increment_le hd b j hC hs.2 (sub_le_self h hs.1)
  change ‖cellI h (b j) (b (j+1)) h - x‖^2 ≤ (h-s)*C at ha
  have hend : cellI h (b j) (b (j+1)) h = b (j+1) := by simp [cellI, hh]
  rw [hend, norm_sub_rev] at ha
  have hb := osc_grid_point_shift_le hd b (j+1) k hk hC
  have hc := osc_cell_increment_le hd b i hC ht.1 (by simpa using ht.2)
  change ‖y - cellI h (b i) (b (i+1)) 0‖^2 ≤ (t-0)*C at hc
  simp only [cellI, zero_div, sub_zero, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, add_zero] at hc
  rw [norm_sub_rev] at hc
  have htri : ‖x-y‖ ≤ ‖x-b (j+1)‖ + ‖b (j+1)-b i‖ + ‖b i-y‖ := by
    simpa only [← dist_eq_norm] using
      (dist_triangle x (b i) y).trans (add_le_add (dist_triangle x (b (j+1)) (b i)) (le_refl (dist (b i) y)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  change ‖b (j+1)-b i‖^2 ≤ _ at hb
  change ‖x-y‖^2 ≤ _
  nlinarith [sq_nonneg (‖x-b (j+1)‖ - ‖b (j+1)-b i‖),
    sq_nonneg (‖b (j+1)-b i‖ - ‖b i-y‖), sq_nonneg (‖x-b (j+1)‖ - ‖b i-y‖)]

/-- Unit sampled mass supplies a node of modulus at most one in every block
of d consecutive nodes (one unit of physical length). -/
theorem osc_exists_small_node {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (j : ZMod (d*d))
    (hm : (1/(d:ℝ)) * ∑ i, ‖b i‖^2 ≤ 1) :
    ∃ k ∈ range d, ‖b (j+k)‖^2 ≤ 1 := by
  have hdd : d ≤ d*d := by nlinarith [Nat.mul_le_mul_left d (show 1 ≤ d from hd)]
  have inj : Set.InjOn (fun t : ℕ => j + (t : ZMod (d*d))) (range d) := by
    intro a ha c hc hac
    have eq := congrArg ZMod.val (add_left_cancel hac)
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hdd),
      ZMod.val_natCast_of_lt ((mem_range.mp hc).trans_le hdd)] using eq
  have total : ∑ i, ‖b i‖^2 ≤ (d:ℝ) := by
    have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
    calc
      _ = (d:ℝ) * ((1/(d:ℝ)) * ∑ i, ‖b i‖^2) := by field_simp
      _ ≤ (d:ℝ) * 1 := mul_le_mul_of_nonneg_left hm hd'.le
      _ = _ := mul_one _
  by_contra! hall
  have strict := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne')
    (fun k hk => hall k hk)
  have bound : ∑ k ∈ range d, ‖b (j+k)‖^2 ≤ ∑ i, ‖b i‖^2 := by
    rw [← sum_image inj (f := fun i => ‖b i‖^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have hlt : (d:ℝ) < ∑ k ∈ range d, ‖b (j+k)‖^2 := by simpa using strict
  exact (not_lt_of_ge (bound.trans total)) hlt

/-- Uniform pointwise boundedness at every grid node, independent of d. -/
theorem osc_node_norm_sq_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (j : ZMod (d*d)) {C : ℝ}
    (hm : (1/(d:ℝ)) * ∑ i, ‖b i‖^2 ≤ 1) (hC : oscForm d b ≤ C) :
    ‖b j‖^2 ≤ 2 * (1+C) := by
  obtain ⟨k,hk,hsmall⟩ := osc_exists_small_node hd b j hm
  have hkd := (mem_range.mp hk).le
  have hdd : d ≤ d*d := by nlinarith [Nat.mul_le_mul_left d (show 1 ≤ d from hd)]
  have hdiff := osc_grid_point_shift_le hd b j k (hkd.trans hdd) hC
  have hC0 : 0 ≤ C := by
    have hkin := (kinetic_le_oscForm b).trans hC
    exact le_trans (by positivity) hkin
  have ratio : (k:ℝ)/d ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast hkd)
  have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_right ratio hC0)
  rw [one_mul] at hdiff'
  have tri : ‖b j‖ ≤ ‖b j - b (j+k)‖ + ‖b (j+k)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (b j - b (j+k)) (b (j+k))
  have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
  nlinarith [sq_nonneg (‖b j - b (j+k)‖ - ‖b (j+k)‖)]

/-- All values of the affine interpolant obey the same grid-independent
bound as its nodes when sampled mass is at most one. -/
theorem osc_cell_norm_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (j : ZMod (d*d)) {C s : ℝ}
    (hm : (1/(d:ℝ)) * ∑ i, ‖b i‖^2 ≤ 1) (hC : oscForm d b ≤ C)
    (hs : s ∈ Set.Icc 0 (1/(d:ℝ))) :
    ‖cellI (1/d) (b j) (b (j+1)) s‖ ≤ Real.sqrt (2*(1+C)) := by
  let w := s / (1/(d:ℝ))
  have hh : 0 < 1/(d:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hw : 0 ≤ w := div_nonneg hs.1 hh.le
  have hw' : w ≤ 1 := (div_le_one hh).mpr hs.2
  have node (i : ZMod (d*d)) : ‖b i‖ ≤ Real.sqrt (2*(1+C)) := by
    have h := osc_node_norm_sq_le hd b i hm hC
    simpa only [Real.sqrt_sq (norm_nonneg (b i))] using Real.sqrt_le_sqrt h
  unfold cellI
  calc
    _ ≤ _ := norm_add_le _ _
    _ = (1-w)*‖b j‖ + w*‖b (j+1)‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      change |1-w| * _ + |w| * _ = _
      rw [abs_of_nonneg (sub_nonneg.mpr hw'), abs_of_nonneg hw]
    _ ≤ (1-w)*Real.sqrt (2*(1+C)) + w*Real.sqrt (2*(1+C)) :=
      add_le_add (mul_le_mul_of_nonneg_left (node j) (sub_nonneg.mpr hw'))
        (mul_le_mul_of_nonneg_left (node (j+1)) hw)
    _ = _ := by ring


open Filter Topology BoundedContinuousFunction

/-- Local compactness criterion for the L4g interpolants. On a fixed compact
metric domain, the uniform value bound and squared increment estimate give
a subsequence convergent in the supremum metric. -/
theorem osc_compact_subseq_of_increment_bound {K : Type*} [MetricSpace K] [CompactSpace K]
    (F : ℕ → K →ᵇ ℂ) {M A : ℝ} (hA : 0 ≤ A)
    (hval : ∀ n x, ‖F n x‖ ≤ M)
    (hinc : ∀ n x y, dist (F n x) (F n y)^2 ≤ A * dist x y) :
    ∃ u : K →ᵇ ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 u) := by
  have heq : Equicontinuous ((↑) : Set.range F → K → ℂ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε^2/(A+1), by positivity, ?_⟩
    intro y hy f
    obtain ⟨n, hn⟩ := f.property
    change dist (f.val x) (f.val y) < ε
    rw [← hn]
    have h := hinc n x y
    rw [dist_comm x y] at h
    have small := (lt_div_iff₀ (by linarith : 0 < A+1)).mp hy
    nlinarith [show 0 ≤ dist y x from dist_nonneg]
  have hc := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) M)
    (isCompact_closedBall _ _) (Set.range F) (by
      rintro f x ⟨n, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hval n x) heq
  obtain ⟨u, _, φ, hφ, hu⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨u, φ, hφ, hu⟩

/-- Physical-coordinate affine interpolation of a cyclic grid. Integer indices
wrap through ZMod, including for negative physical coordinates. -/
noncomputable def oscPhysicalInterp {d : ℕ} (b : ZMod (d*d) → ℂ) (x : ℝ) : ℂ :=
  let j : ZMod (d*d) := (⌊x * (d:ℝ)⌋ : ℤ)
  cellI (1/(d:ℝ)) (b j) (b (j+1)) (Int.fract (x * (d:ℝ)) / d)

/-- The physical-coordinate interpolant satisfies the cell bound on the whole line. -/
theorem osc_physical_interp_norm_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (x : ℝ) {C : ℝ}
    (hm : (1/(d:ℝ)) * ∑ i, ‖b i‖^2 ≤ 1) (hC : oscForm d b ≤ C) :
    ‖oscPhysicalInterp b x‖ ≤ Real.sqrt (2*(1+C)) := by
  unfold oscPhysicalInterp
  apply osc_cell_norm_le hd b _ hm hC
  exact ⟨div_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg d),
    div_le_div_of_nonneg_right (Int.fract_lt_one _).le (Nat.cast_nonneg d)⟩

/-- Physical-coordinate increments for points in the same grid cell. -/
theorem osc_physical_same_cell_increment_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {C x y : ℝ} (hC : oscForm d b ≤ C) (hxy : x ≤ y)
    (hcell : ⌊x*(d:ℝ)⌋ = ⌊y*(d:ℝ)⌋) :
    ‖oscPhysicalInterp b y - oscPhysicalInterp b x‖^2 ≤ (y-x)*C := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have delta : Int.fract (y*d)/d - Int.fract (x*d)/d = y-x := by
    unfold Int.fract
    rw [hcell]
    field_simp [hp.ne'] <;> ring
  have hx := div_nonneg (Int.fract_nonneg (x*(d:ℝ))) hp.le
  have hy := div_le_div_of_nonneg_right (Int.fract_lt_one (y*(d:ℝ))).le hp.le
  unfold oscPhysicalInterp
  rw [hcell]
  rw [← delta]
  apply osc_cell_increment_le hd b _ hC <;> linarith

/-- Across distinct cells, express the forward path length in physical
coordinates. The intervening k edges may traverse the cyclic seam. -/
theorem osc_physical_cross_cell_increment_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {C x y : ℝ} (hC : oscForm d b ≤ C)
    (k : ℕ) (hk : k ≤ d*d)
    (hcell : ⌊y*(d:ℝ)⌋ = ⌊x*(d:ℝ)⌋ + 1 + (k:ℤ)) :
    ‖oscPhysicalInterp b x - oscPhysicalInterp b y‖^2 ≤ 3*(y-x)*C := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have mem (z : ℝ) : Int.fract (z*d)/d ∈ Set.Icc (0:ℝ) (1/d) :=
    ⟨div_nonneg (Int.fract_nonneg _) hp.le,
      div_le_div_of_nonneg_right (Int.fract_lt_one _).le hp.le⟩
  have h := osc_cross_cell_increment_le hd b
    ((⌊x*(d:ℝ)⌋ : ℤ) : ZMod (d*d)) k hk hC (mem x) (mem y)
  dsimp only at h
  have idx : ((⌊y*(d:ℝ)⌋ : ℤ) : ZMod (d*d)) =
      ((⌊x*(d:ℝ)⌋ : ℤ) : ZMod (d*d)) + 1 + (k : ZMod (d*d)) := by
    rw [hcell]
    push_cast <;> rfl
  have len : (1/(d:ℝ) - Int.fract (x*d)/d) + (k:ℝ)/d + Int.fract (y*d)/d = y-x := by
    unfold Int.fract
    rw [hcell]
    push_cast
    field_simp [hp.ne'] <;> ring
  unfold oscPhysicalInterp
  rw [idx]
  rwa [len] at h

/-- A mesh-independent local modulus for physical points at distance at most one. -/
theorem osc_physical_unit_increment_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {C x y : ℝ} (hC : oscForm d b ≤ C)
    (hxy : x ≤ y) (hlen : y-x ≤ 1) :
    ‖oscPhysicalInterp b x - oscPhysicalInterp b y‖^2 ≤ 3*(y-x)*C := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hfloor := Int.floor_mono (mul_le_mul_of_nonneg_right hxy hp.le)
  by_cases he : ⌊x*(d:ℝ)⌋ = ⌊y*(d:ℝ)⌋
  · have h := osc_physical_same_cell_increment_le hd b hC hxy he
    rw [norm_sub_rev] at h
    have hn : 0 ≤ (y-x)*C := (sq_nonneg _).trans h
    linarith
  · have hdist : y*(d:ℝ) ≤ x*d + d := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlen) hp.le]
    have upper := Int.floor_mono hdist
    rw [Int.floor_add_natCast] at upper
    let k := (⌊y*(d:ℝ)⌋ - ⌊x*(d:ℝ)⌋ - 1).toNat
    have hk : (k:ℤ) = ⌊y*(d:ℝ)⌋ - ⌊x*(d:ℝ)⌋ - 1 := Int.toNat_of_nonneg (by omega)
    have hkd : k ≤ d := by omega
    apply osc_physical_cross_cell_increment_le hd b hC k
    · exact hkd.trans (by nlinarith [Nat.mul_le_mul_left d (show 1 ≤ d from hd)])
    · omega

/-- A common form bound gives equicontinuity on the real line even when the
periodic grid changes with the sequence index. -/
theorem osc_physical_equicontinuous (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C) :
    Equicontinuous (fun n => oscPhysicalInterp (b n)) := by
  have hC0 : 0 ≤ C := by
    have h := (kinetic_le_oscForm (b 0)).trans (hC 0)
    exact le_trans (by positivity) h
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  refine ⟨min 1 (ε^2/(3*C+1)), lt_min (by norm_num) (by positivity), ?_⟩
  intro y hy n
  have h1 := (lt_min_iff.mp hy).1
  have h2 := (lt_div_iff₀ (by positivity : 0 < 3*C+1)).mp (lt_min_iff.mp hy).2
  have hbound : dist (oscPhysicalInterp (b n) x) (oscPhysicalInterp (b n) y)^2 ≤
      3 * dist y x * C := by
    rcases le_total x y with h | h
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)] at h1 ⊢
      rw [dist_eq_norm]
      exact osc_physical_unit_increment_le (hd n) (b n) (hC n) h h1.le
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at h1 ⊢
      rw [dist_comm]
      rw [dist_eq_norm]
      exact osc_physical_unit_increment_le (hd n) (b n) (hC n) h h1.le
  nlinarith [show 0 ≤ dist y x from dist_nonneg]

/-- Actual oscillator interpolants have a uniformly convergent subsequence
on each fixed compact interval, with no mesh growth hypothesis. -/
theorem osc_physical_interval_subseq (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C)
    (hm : ∀ n, (1/(d n:ℝ)) * ∑ j, ‖b n j‖^2 ≤ 1) (a z : ℝ) :
    ∃ u : Set.Icc a z →ᵇ ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x : Set.Icc a z,
        dist (oscPhysicalInterp (b (φ n)) x) (u x) < ε := by
  have eqc := osc_physical_equicontinuous d hd b hC
  let F (n : ℕ) : Set.Icc a z →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => oscPhysicalInterp (b n) x, (eqc.continuous n).comp continuous_subtype_val⟩
  have he : Equicontinuous ((↑) : Set.range F → Set.Icc a z → ℂ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.equicontinuousAt_iff.mp (eqc x.val) ε hε
    refine ⟨δ,hδ,?_⟩
    intro y hy f
    obtain ⟨n, hn⟩ := f.property
    change dist (f.val x) (f.val y) < ε
    rw [← hn]
    exact h y.val hy n
  have hc := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0:ℂ) (Real.sqrt (2*(1+C)))) (isCompact_closedBall _ _)
    (Set.range F) (by
      rintro f x ⟨n,rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖oscPhysicalInterp (b n) x.val‖ ≤ _
      exact osc_physical_interp_norm_le (hd n) (b n) x.val (hm n) (hC n)) he
  obtain ⟨u, _, φ, hφ, hu⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨u, φ, hφ, ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  intro x
  change dist ((F (φ n)) x) (u x) < ε
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hn

/-- One subsequence works simultaneously on the exhaustion by [-m,m]. -/
theorem osc_physical_exhaustion_subseq (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C)
    (hm : ∀ n, (1/(d n:ℝ)) * ∑ j, ‖b n j‖^2 ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ,
      ∃ u : Set.Icc (-(m:ℝ)) (m:ℝ) →ᵇ ℂ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        ∀ x : Set.Icc (-(m:ℝ)) (m:ℝ), dist (oscPhysicalInterp (b (φ n)) x) (u x) < ε := by
  have eqc := osc_physical_equicontinuous d hd b hC
  let F (a z : ℝ) (n : ℕ) : Set.Icc a z →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => oscPhysicalInterp (b n) x, (eqc.continuous n).comp continuous_subtype_val⟩
  have compactRange (a z : ℝ) : IsCompact (closure (Set.range (F a z))) := by
    have he : Equicontinuous ((↑) : Set.range (F a z) → Set.Icc a z → ℂ) := by
      intro x
      apply Metric.equicontinuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := Metric.equicontinuousAt_iff.mp (eqc x.val) ε hε
      refine ⟨δ,hδ,?_⟩
      intro y hy f
      obtain ⟨n, hn⟩ := f.property
      change dist (f.val x) (f.val y) < ε
      rw [← hn]
      exact h y.val hy n
    exact BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0:ℂ) (Real.sqrt (2*(1+C)))) (isCompact_closedBall _ _)
      (Set.range (F a z)) (by
        rintro f x ⟨n,rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖oscPhysicalInterp (b n) x.val‖ ≤ _
        exact osc_physical_interp_norm_le (hd n) (b n) x.val (hm n) (hC n)) he
  let S (m : ℕ) := closure (Set.range (F (-(m:ℝ)) m))
  let G (n m : ℕ) : Set.Icc (-(m:ℝ)) (m:ℝ) →ᵇ ℂ := F _ _ n
  have hc := isCompact_univ_pi (fun m : ℕ => compactRange (-(m:ℝ)) m)
  have hg (n : ℕ) : G n ∈ Set.univ.pi S := fun m _ => subset_closure (Set.mem_range_self n)
  obtain ⟨u, _, φ, hφ, hu⟩ := hc.tendsto_subseq hg
  refine ⟨φ, hφ, fun m => ⟨u m, ?_⟩⟩
  have hmconv := (tendsto_pi_nhds.mp hu) m
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hmconv ε hε] with n hn
  intro x
  change dist ((G (φ n) m) x) (u m x) < ε
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hn

/-- The exhaustion limits agree on overlaps, giving a single global function
to which the physical interpolants converge uniformly on every exhaustion interval. -/
theorem osc_physical_global_limit (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C)
    (hm : ∀ n, (1/(d n:ℝ)) * ∑ j, ‖b n j‖^2 ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → ℂ, ∀ m : ℕ,
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-(m:ℝ)) (m:ℝ),
        dist (oscPhysicalInterp (b (φ n)) x) (u x) < ε := by
  obtain ⟨φ,hφ,h⟩ := osc_physical_exhaustion_subseq d hd b hC hm
  choose v hv using h
  have pt (m : ℕ) (x : Set.Icc (-(m:ℝ)) (m:ℝ)) :
      Tendsto (fun n => oscPhysicalInterp (b (φ n)) x) atTop (𝓝 (v m x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hv m ε hε).mono fun n hn => hn x
  have existsLimit (x : ℝ) : ∃ z : ℂ,
      Tendsto (fun n => oscPhysicalInterp (b (φ n)) x) atTop (𝓝 z) := by
    obtain ⟨m, hm'⟩ := exists_nat_gt |x|
    have hx := abs_le.mp hm'.le
    exact ⟨_, pt m ⟨x,hx⟩⟩
  choose u hu using existsLimit
  refine ⟨φ,hφ,u,?_⟩
  intro m ε hε
  filter_upwards [hv m ε hε] with n hn
  intro x hx
  have he := tendsto_nhds_unique (hu x) (pt m ⟨x,hx⟩)
  rw [he]
  exact hn ⟨x,hx⟩

/-- Left-endpoint step interpolant on the periodic grid in physical coordinates. -/
noncomputable def oscPhysicalStep {d : ℕ} (b : ZMod (d*d) → ℂ) (x : ℝ) : ℂ :=
  b ((⌊x*(d:ℝ)⌋ : ℤ) : ZMod (d*d))

/-- Uniform squared error between step and affine interpolation at any real point. -/
theorem osc_physical_step_error_sq_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) {C : ℝ} (hC : oscForm d b ≤ C) (x : ℝ) :
    ‖oscPhysicalInterp b x - oscPhysicalStep b x‖^2 ≤ (1/(d:ℝ))*C := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let j : ZMod (d*d) := (⌊x*(d:ℝ)⌋ : ℤ)
  let t := Int.fract (x*d)/d
  have ht : 0 ≤ t := div_nonneg (Int.fract_nonneg _) hp.le
  have hlen : t ≤ 1/(d:ℝ) := div_le_div_of_nonneg_right (Int.fract_lt_one _).le hp.le
  have h := osc_cell_increment_le hd b j hC ht (by simpa using hlen)
  have hC0 : 0 ≤ C := le_trans (by positivity) ((kinetic_le_oscForm b).trans hC)
  change ‖cellI (1/d) (b j) (b (j+1)) t - b j‖^2 ≤ _
  have hz : cellI (1/(d:ℝ)) (b j) (b (j+1)) 0 = b j := by simp [cellI]
  rw [hz, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right hlen hC0)

/-- Restrict the left-endpoint step function to the centered half-open period
[-d/2,d/2), extending it by zero to the rest of the line. -/
noncomputable def oscCenteredStep {d : ℕ} (b : ZMod (d*d) → ℂ) (x : ℝ) : ℂ :=
  if x ∈ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2) then oscPhysicalStep b x else 0

/-- On any fixed bounded interval the centered and periodic step functions
eventually agree everywhere as the period tends to infinity. -/
theorem osc_centered_step_eventually_eq (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-(m:ℝ)) (m:ℝ),
      oscCenteredStep (b n) x = oscPhysicalStep (b n) x := by
  filter_upwards [(tendsto_atTop.1 hd) (2*m+1)] with n hn
  intro x hx
  have hreal : (2:ℝ)*m+1 ≤ d n := by exact_mod_cast hn
  have hmem : x ∈ Set.Ico (-(d n:ℝ)/2) ((d n:ℝ)/2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [oscCenteredStep, hmem]

/-- Both the centered step functions and the affine interpolants approach
the same global limit locally uniformly as the grid periods diverge. -/
theorem osc_centered_step_local_limit (d : ℕ → ℕ) [∀ n, NeZero (d n * d n)]
    (hd : ∀ n, 0 < d n) (hg : Tendsto d atTop atTop)
    (b : ∀ n, ZMod (d n * d n) → ℂ) {C : ℝ}
    (hC : ∀ n, oscForm (d n) (b n) ≤ C)
    (hm : ∀ n, (1/(d n:ℝ)) * ∑ j, ‖b n j‖^2 ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → ℂ, ∀ m : ℕ,
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-(m:ℝ)) (m:ℝ),
        dist (oscPhysicalInterp (b (φ n)) x) (u x) < ε ∧
        dist (oscCenteredStep (b (φ n)) x) (u x) < ε := by
  obtain ⟨φ,hφ,u,hu⟩ := osc_physical_global_limit d hd b hC hm
  refine ⟨φ,hφ,u,?_⟩
  intro m ε hε
  have he : 0 < (ε/2)^2 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (C / (ε/2)^2)
  have hlarge := (tendsto_atTop.1 (hg.comp hφ.tendsto_atTop)) N
  have hc := hφ.tendsto_atTop.eventually (osc_centered_step_eventually_eq d hg b m)
  filter_upwards [hlarge,hc,hu m (ε/2) (by positivity)] with n hn hcen hloc
  intro x hx
  have ha := hloc x hx
  refine ⟨ha.trans (by linarith), ?_⟩
  rw [hcen x hx]
  have hp : (0:ℝ) < d (φ n) := Nat.cast_pos.mpr (hd _)
  have hN' : (N:ℝ) ≤ d (φ n) := by exact_mod_cast hn
  have hs := (div_lt_iff₀ he).mp (hN.trans_le hN')
  have hsmall : C / d (φ n) < (ε/2)^2 := (div_lt_iff₀ hp).mpr (by linarith)
  have herr := osc_physical_step_error_sq_le (hd _) (b (φ n)) (hC _) x
  rw [one_div_mul_eq_div] at herr
  have hdist : dist (oscPhysicalStep (b (φ n)) x) (oscPhysicalInterp (b (φ n)) x) < ε/2 := by
    rw [dist_comm,dist_eq_norm]
    nlinarith
  exact (dist_triangle _ (oscPhysicalInterp (b (φ n)) x) _).trans_lt (by linarith)

/-- Every centered zero-extended step is square integrable on the line,
independently of the mass and energy estimates. -/
theorem osc_centered_step_memLp {d : ℕ} [NeZero (d*d)] (b : ZMod (d*d) → ℂ) :
    MemLp (oscCenteredStep b) 2 volume := by
  let S := Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2)
  let M : ℝ := ∑ j, ‖b j‖
  have hS : MeasurableSet S := measurableSet_Ico
  have hstep : Measurable (oscPhysicalStep b) :=
    (measurable_of_countable (fun j : ℤ => b (j : ZMod (d*d)))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const (d:ℝ)))
  have hrepr : oscCenteredStep b = S.indicator (oscPhysicalStep b) := by
    funext x
    by_cases hx : x ∈ S <;> simp [oscCenteredStep, Set.indicator, S] at hx ⊢ <;> simp_all
  rw [hrepr]
  have major : MemLp (S.indicator (fun _ => M)) 2 volume :=
    memLp_indicator_const _ hS.nullMeasurableSet _ (Or.inr (by
      simp [S, Real.volume_Ico]))
  apply major.mono' (hstep.indicator hS).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (b i))
      (Finset.mem_univ ((⌊x*(d:ℝ)⌋ : ℤ) : ZMod (d*d)))
  · simp [Set.indicator_of_notMem hx]

/-- On any integer-indexed physical grid cell, including negative indices,
the integral of squared step modulus equals the sampled mass of that cell. -/
theorem osc_physical_step_cell_mass {d : ℕ} (hd : 0 < d) (b : ZMod (d*d) → ℂ) (k : ℤ) :
    (∫ x in Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d), ‖oscPhysicalStep b x‖^2) =
      (1/(d:ℝ)) * ‖b (k : ZMod (d*d))‖^2 := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hlen : (k:ℝ)/d ≤ ((k:ℝ)+1)/d := div_le_div_of_nonneg_right (by linarith) hp.le
  calc
    _ = ∫ _ in Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d), ‖b (k : ZMod (d*d))‖^2 := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      have hf : ⌊x*(d:ℝ)⌋ = k := Int.floor_eq_iff.mpr
        ⟨(div_le_iff₀ hp).mp hx.1, (lt_div_iff₀ hp).mp hx.2⟩
      simp only [oscPhysicalStep, hf]
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ico_of_le hlen, smul_eq_mul]
      ring

/-- The exact integrated mass over a finite selection of physical cells. -/
theorem osc_physical_step_cells_mass {d : ℕ} (hd : 0 < d) (b : ZMod (d*d) → ℂ)
    (t : Finset ℤ) :
    (∫ x in ⋃ k ∈ t, Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d), ‖oscPhysicalStep b x‖^2) =
      (1/(d:ℝ)) * ∑ k ∈ t, ‖b (k : ZMod (d*d))‖^2 := by
  let cell (k : ℤ) := Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d)
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have idx (k : ℤ) (x : ℝ) (hx : x ∈ cell k) : ⌊x*(d:ℝ)⌋ = k :=
    Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hp).mp hx.1, (lt_div_iff₀ hp).mp hx.2⟩
  change (∫ x in ⋃ k ∈ t, cell k, ‖oscPhysicalStep b x‖^2) = _
  rw [integral_biUnion_finset t (fun _ _ => measurableSet_Ico) (fun i _ j _ hij =>
    Set.disjoint_left.mpr fun x hi hj => hij ((idx i x hi).symm.trans (idx j x hj)))]
  · simp only [osc_physical_step_cell_mass hd, Finset.mul_sum]
  · intro k _
    apply (integrableOn_congr_fun (g := fun _ => ‖b (k : ZMod (d*d))‖^2) ?_ measurableSet_Ico).mpr
    · exact integrableOn_const (by simp [Real.volume_Ico])
    · intro x hx
      simp only [oscPhysicalStep, idx k x hx]

/-- Clipping a physical cell by a measurable tail region and the centered
period costs at most the full sampled mass of that cell. -/
theorem osc_centered_partial_cell_mass_le {d : ℕ} (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (k : ℤ) {S : Set ℝ} (hS : MeasurableSet S)
    (hcell : S ⊆ Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d))
    (hperiod : S ⊆ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2)) :
    (∫ x in S, ‖oscCenteredStep b x‖^2) ≤ (1/(d:ℝ))*‖b (k : ZMod (d*d))‖^2 := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hlen : (k:ℝ)/d ≤ ((k:ℝ)+1)/d := div_le_div_of_nonneg_right (by linarith) hp.le
  have heq : (∫ x in S, ‖oscCenteredStep b x‖^2) =
      ∫ _ in S, ‖b (k : ZMod (d*d))‖^2 := by
    apply setIntegral_congr_fun hS
    intro x hx
    have h := hcell hx
    have hf : ⌊x*(d:ℝ)⌋ = k := Int.floor_eq_iff.mpr
      ⟨(div_le_iff₀ hp).mp h.1, (lt_div_iff₀ hp).mp h.2⟩
    simp [oscCenteredStep, hperiod hx, oscPhysicalStep, hf]
  rw [heq, setIntegral_const, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    volume.real S ≤ volume.real (Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d)) :=
      measureReal_mono hcell (by simp [Real.volume_Ico])
    _ = _ := by rw [Real.volume_real_Ico_of_le hlen]; ring

/-- Sum the clipped-cell bounds on a finite selection. Each measurable piece
may be cut both by the centered period and by the integration boundary. -/
theorem osc_centered_partial_cells_mass_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (t : Finset ℤ) (S : ℤ → Set ℝ)
    (hm : ∀ k ∈ t, MeasurableSet (S k))
    (hc : ∀ k ∈ t, S k ⊆ Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d))
    (hp : ∀ k ∈ t, S k ⊆ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2)) :
    (∫ x in ⋃ k ∈ t, S k, ‖oscCenteredStep b x‖^2) ≤
      (1/(d:ℝ))*∑ k ∈ t, ‖b (k : ZMod (d*d))‖^2 := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have idx (k : ℤ) (hk : k ∈ t) (x : ℝ) (hx : x ∈ S k) : ⌊x*(d:ℝ)⌋ = k :=
    Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hd').mp (hc k hk hx).1,
      (lt_div_iff₀ hd').mp (hc k hk hx).2⟩
  have hint : Integrable (fun x => ‖oscCenteredStep b x‖^2) volume :=
    (osc_centered_step_memLp b).integrable_norm_pow (p := 2) (by decide)
  rw [integral_biUnion_finset t hm (fun i hi j hj hij => Set.disjoint_left.mpr
    fun x hx hy => hij ((idx i hi x hx).symm.trans (idx j hj x hy)))
    (fun _ _ => hint.integrableOn), Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    osc_centered_partial_cell_mass_le hd b k (hm k hk) (hc k hk) (hp k hk)

/-- Integrated tail estimate for a selection of clipped cells whose residues
are distinct and whose physical grid nodes all lie past the sampled cutoff. -/
theorem osc_centered_tail_selection_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    (b : ZMod (d*d) → ℂ) (t : Finset ℤ) (S : ℤ → Set ℝ) {R C : ℝ}
    (hR : 0 < R) (hC : oscForm d b ≤ C)
    (hm : ∀ k ∈ t, MeasurableSet (S k))
    (hc : ∀ k ∈ t, S k ⊆ Set.Ico ((k:ℝ)/d) (((k:ℝ)+1)/d))
    (hp : ∀ k ∈ t, S k ⊆ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2))
    (hinj : Set.InjOn (fun k : ℤ => (k : ZMod (d*d))) (t : Set ℤ))
    (hfar : ∀ k ∈ t, let j := (k : ZMod (d*d))
      R ≤ min ((j.val:ℝ)/d) ((d:ℝ) - j.val/d)) :
    (∫ x in ⋃ k ∈ t, S k, ‖oscCenteredStep b x‖^2) ≤ C/(16*R^2) := by
  let w (j : ZMod (d*d)) : ℝ :=
    if R ≤ min ((j.val:ℝ)/d) ((d:ℝ) - j.val/d) then ‖b j‖^2 else 0
  have sumBound : (∑ k ∈ t, ‖b (k : ZMod (d*d))‖^2) ≤ ∑ j, w j := by
    calc
      _ = ∑ k ∈ t, w (k : ZMod (d*d)) :=
        Finset.sum_congr rfl fun k hk => by
          unfold w
          rw [if_pos (hfar k hk)]
      _ = ∑ j ∈ t.image (fun k : ℤ => (k : ZMod (d*d))), w j := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => by
        dsimp [w]; split <;> positivity)
  exact (osc_centered_partial_cells_mass_le hd b t S hm hc hp).trans
    ((mul_le_mul_of_nonneg_left sumBound (by positivity : 0 ≤ 1/(d:ℝ))).trans
      (osc_sampled_tail_mass_le hd b hR hC))

/-- On the centered period the sampled circular radius loses at most one
mesh width relative to the physical radius, including the cell at the seam. -/
theorem osc_centered_cell_radius_le {d : ℕ} [NeZero (d*d)] (hd : 0 < d)
    {x : ℝ} (hx : x ∈ Set.Ico (-(d:ℝ)/2) ((d:ℝ)/2)) :
    let j : ZMod (d*d) := (⌊x*(d:ℝ)⌋ : ℤ)
    |x| - 1/(d:ℝ) ≤ min ((j.val:ℝ)/d) ((d:ℝ) - j.val/d) := by
  let k := ⌊x*(d:ℝ)⌋
  let n : ℤ := (d*d : ℕ)
  let j : ZMod (d*d) := k
  change |x| - 1/(d:ℝ) ≤ min ((j.val:ℝ)/d) ((d:ℝ) - j.val/d)
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hN : (0:ℤ) < n := by dsimp [n]; positivity
  have hn : (n:ℝ) = (d:ℝ)*d := by simp [n]
  have hf : (k:ℝ) ≤ x*d := Int.floor_le _
  have hg : x*(d:ℝ) < k+1 := Int.lt_floor_add_one _
  have hl := mul_le_mul_of_nonneg_right hx.1 hp.le
  have hu := mul_lt_mul_of_pos_right hx.2 hp
  have hklo : -n ≤ k := by
    by_contra! h
    have hi : k+1 ≤ -n := by omega
    have hi' : (k:ℝ)+1 ≤ -(n:ℝ) := by exact_mod_cast hi
    nlinarith [sq_nonneg (d:ℝ)]
  have hkhi : k < n := by
    apply (Int.cast_lt (R := ℝ)).mp
    nlinarith [sq_pos_of_pos hp]
  have hj : (j.val:ℤ) = k % n := ZMod.val_intCast k
  have bound (v : ℝ) (hv : (j.val:ℝ) = v)
      (h₁ : |x| * (d:ℝ)-1 ≤ v) (h₂ : |x| * (d:ℝ)-1 ≤ (d:ℝ)*d-v) :
      |x| - 1/(d:ℝ) ≤ min ((j.val:ℝ)/d) ((d:ℝ) - j.val/d) := by
    rw [hv, le_min_iff]
    constructor <;> field_simp [hp.ne'] <;> linarith
  by_cases hk : 0 ≤ k
  · rw [Int.emod_eq_of_lt hk hkhi] at hj
    have hx₀ : 0 ≤ x := by
      by_contra! hxneg
      have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
      linarith [mul_neg_of_neg_of_pos hxneg hp]
    apply bound k (by exact_mod_cast hj) <;> rw [abs_of_nonneg hx₀] <;> nlinarith
  · have he : k % n = k+n := by
      calc
        k % n = (k+n) % n := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    rw [he] at hj
    have hx₀ : x ≤ 0 := by
      by_contra! hxpos
      exact hk (Int.floor_nonneg.mpr (mul_nonneg hxpos.le hp.le))
    apply bound ((k:ℝ)+n) (by exact_mod_cast hj) <;> rw [abs_of_nonpos hx₀] <;> nlinarith

end BLT

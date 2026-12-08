module

public import BLTAudit.BallGrowth
public import BLTAudit.RadialLog
public import BLTAudit.BadPlaquettes
public import BLTAudit.LowerBoundBookkeeping

@[expose] public section

/-!
# M6. The test function of the ball growth (§4.3, lower bound by duality)

Roadmap section M ([HLζ] by discrete duality), item M6. Given an epoch structure
`E : GrowthEpochs d R T B` of the ball growth (M4) for a finite set `B` of plaquettes on the flat
torus of side `d`, this file defines

* `blockCharge d ζ S = ∑_{p ∈ S} n_p`, the charge of a block (`n_p = plaquetteCharge`);
* `growthPsi E ζ = ∑_k ∑_{S ∈ P k} Q_S · radLog (ρ_S t_k) (ρ_S t_{k+1}) (c_S)`, the test function
  on `ℂ` (`radLog` is the radial clamped logarithm of M5);
* `growthL E ζ = ∑_k log (t_{k+1} / t_k) ∑_S Q_S²`;
* `plaqAvg ψ q r = ∫_{square (q, r)} ψ`, the plaquette averages,

and proves, for `0 < d` and `4 R < d`:

* `plaqAvg_growthPsi_eq_of_close`: two plaquettes of `B` whose centres are at torus distance `< 20`
  have the same average (on the square of `p ∈ B`, `growthPsi` is the constant
  `∑_k Q_{S_k(p)} log (t_{k+1}/t_k)`, and two such plaquettes lie in the same block of every
  epoch, by `disj` and `margin`);
* `plaqAvg_growthPsi_add_period_q`, `plaqAvg_growthPsi_add_period_r`: the averages are
  `d`-periodic in both indices (periodicity of `radLog`, translation invariance of Lebesgue
  measure);
* `sum_plaqAvg_mul_charge`: `∑_p Ψ_p n_p = L` if the charge vanishes off `B ⊆ [0, d)²`
  (sum over the partition of `B` into blocks);
* `abs_sum_plaqAvg_le`: `|∑_p Ψ_p| ≤ π R² L` (the squares tile the period box,
  `∫_{periodBox} radLog ≤ π b² log (b / a)`, `b ≤ R`, `|Q| ≤ Q²` for integers);
* `log_le_growthL`: `log T ≤ L` when the charges of `B` sum to one (`∑_S Q_S² ≥ 1` in every epoch,
  telescoping of the logarithms).

Helpers (prefix `testFn_`): the value `testFn_val` of `growthPsi` on the square of a plaquette of
`B`, the Lebesgue measure `1` of a unit square, the tiling of the period box by the squares, the
translation of set integrals, and integrability of `growthPsi` on the period box.

Not proved here: the existence of the ball growth and the disjointness of the swept annuli (M4),
the integrals of the radial logarithm (M5), the Dirichlet bound `∑ X² ≤ 2π L` (M7), discrete
duality (M8) and their assembly (M9); nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Finset MeasureTheory

/-- Charge of a block. -/
def blockCharge (d : ℕ) (ζ : ℤ × ℤ → ℂ) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ S, (plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) : ℝ)

/-- The test function of the ball growth. -/
def growthPsi {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B) (ζ : ℤ × ℤ → ℂ)
    (z : ℂ) : ℝ :=
  ∑ k ∈ range E.K, ∑ S ∈ E.P k,
    blockCharge d ζ S * radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z

/-- `L = ∑_k log (t_{k+1}/t_k) ∑_S Q_S²`. -/
def growthL {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B) (ζ : ℤ × ℤ → ℂ) : ℝ :=
  ∑ k ∈ range E.K, Real.log (E.t (k + 1) / E.t k) * ∑ S ∈ E.P k, blockCharge d ζ S ^ 2

/-- Plaquette average (= integral over the unit square). -/
def plaqAvg (ψ : ℂ → ℝ) (q r : ℤ) : ℝ := ∫ z in plaqSquare q r, ψ z

/-! ### Squares, the period box and Lebesgue measure -/

/-- Membership in a plaquette square. -/
theorem testFn_mem_plaqSquare {q r : ℤ} {z : ℂ} :
    z ∈ plaqSquare q r ↔ (q : ℝ) ≤ z.re ∧ z.re < q + 1 ∧ (r : ℝ) ≤ z.im ∧ z.im < r + 1 :=
  Iff.rfl

/-- Membership in the period box. -/
theorem testFn_mem_periodBox {D : ℝ} {z : ℂ} :
    z ∈ periodBox D ↔ 0 ≤ z.re ∧ z.re < D ∧ 0 ≤ z.im ∧ z.im < D :=
  Iff.rfl

/-- Membership in a half-open box of `ℂ`, written as a preimage under
`Complex.measurableEquivRealProd`. -/
theorem testFn_mem_IcoBox {a b a' b' : ℝ} {w : ℂ} :
    w ∈ Complex.measurableEquivRealProd ⁻¹' (Set.Ico a b ×ˢ Set.Ico a' b') ↔
      (a ≤ w.re ∧ w.re < b) ∧ (a' ≤ w.im ∧ w.im < b') :=
  Iff.rfl

/-- A plaquette square as a preimage of a product of intervals. -/
theorem testFn_plaqSquare_eq_preimage (q r : ℤ) :
    plaqSquare q r = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (q : ℝ) ((q : ℝ) + 1) ×ˢ Set.Ico (r : ℝ) ((r : ℝ) + 1)) := by
  ext z
  rw [testFn_mem_plaqSquare, testFn_mem_IcoBox]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩

/-- Plaquette squares are measurable. -/
theorem testFn_measurableSet_plaqSquare (q r : ℤ) : MeasurableSet (plaqSquare q r) := by
  rw [testFn_plaqSquare_eq_preimage]
  first
    | exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
    | exact (MeasurableEquiv.measurableSet_preimage _).mpr (measurableSet_Ico.prod measurableSet_Ico)

/-- A unit square has Lebesgue measure `1`. -/
theorem testFn_volume_plaqSquare (q r : ℤ) : volume (plaqSquare q r) = 1 := by
  have hpre : volume (plaqSquare q r) =
      (volume : Measure (ℝ × ℝ)) (Set.Ico (q : ℝ) ((q : ℝ) + 1) ×ˢ Set.Ico (r : ℝ) ((r : ℝ) + 1)) := by
    rw [testFn_plaqSquare_eq_preimage]
    exact Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
  have hprod : (volume : Measure (ℝ × ℝ))
      (Set.Ico (q : ℝ) ((q : ℝ) + 1) ×ˢ Set.Ico (r : ℝ) ((r : ℝ) + 1)) =
      volume (Set.Ico (q : ℝ) ((q : ℝ) + 1)) * volume (Set.Ico (r : ℝ) ((r : ℝ) + 1)) :=
    Measure.prod_prod _ _
  have e1 : (q : ℝ) + 1 - q = 1 := by ring
  have e2 : (r : ℝ) + 1 - r = 1 := by ring
  rw [hpre, hprod, Real.volume_Ico, Real.volume_Ico, e1, e2, ENNReal.ofReal_one, one_mul]

/-- The real-valued measure of a unit square is `1`. -/
theorem testFn_volumeReal_plaqSquare (q r : ℤ) : (volume : Measure ℂ).real (plaqSquare q r) = 1 := by
  rw [measureReal_def, testFn_volume_plaqSquare, ENNReal.toReal_one]

/-- An integer is determined by any real number in `[m, m + 1)`. -/
theorem testFn_int_eq_of_mem {m n : ℤ} {a : ℝ} (h1 : (m : ℝ) ≤ a) (h2 : a < m + 1)
    (h3 : (n : ℝ) ≤ a) (h4 : a < n + 1) : m = n := by
  have hm : ⌊a⌋ = m := Int.floor_eq_iff.mpr ⟨h1, h2⟩
  have hn : ⌊a⌋ = n := Int.floor_eq_iff.mpr ⟨h3, h4⟩
  exact hm.symm.trans hn

/-- Squares of distinct plaquettes are disjoint. -/
theorem testFn_plaqSquare_disjoint {x y : ℕ × ℕ} (hxy : x ≠ y) :
    Disjoint (plaqSquare (x.1 : ℤ) (x.2 : ℤ)) (plaqSquare (y.1 : ℤ) (y.2 : ℤ)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [testFn_mem_plaqSquare] at hz1 hz2
  obtain ⟨a1, a2, a3, a4⟩ := hz1
  obtain ⟨b1, b2, b3, b4⟩ := hz2
  have e1 : (x.1 : ℤ) = (y.1 : ℤ) := testFn_int_eq_of_mem a1 a2 b1 b2
  have e2 : (x.2 : ℤ) = (y.2 : ℤ) := testFn_int_eq_of_mem a3 a4 b3 b4
  have e1' : x.1 = y.1 := by exact_mod_cast e1
  have e2' : x.2 = y.2 := by exact_mod_cast e2
  exact hxy (Prod.ext e1' e2')

/-- The squares of the plaquettes of `[0, d)²` tile the period box. -/
theorem testFn_iUnion_plaqSquare (d : ℕ) :
    (⋃ x ∈ range d ×ˢ range d, plaqSquare (x.1 : ℤ) (x.2 : ℤ)) = periodBox (d : ℝ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have hx1' : x.1 < d := Finset.mem_range.mp hx1
    have hx2' : x.2 < d := Finset.mem_range.mp hx2
    have h1 : x.1 + 1 ≤ d := by omega
    have h2 : x.2 + 1 ≤ d := by omega
    have h1' : (x.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h1
    have h2' : (x.2 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h2
    have h0 : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ (x.2 : ℝ) := Nat.cast_nonneg _
    rw [testFn_mem_plaqSquare] at hzx
    simp only [Int.cast_natCast] at hzx
    obtain ⟨a1, a2, a3, a4⟩ := hzx
    rw [testFn_mem_periodBox]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hz
    rw [testFn_mem_periodBox] at hz
    obtain ⟨a1, a2, a3, a4⟩ := hz
    refine Set.mem_iUnion₂.mpr ⟨(⌊z.re⌋₊, ⌊z.im⌋₊), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.floor_lt a1).mpr a2),
        Finset.mem_range.mpr ((Nat.floor_lt a3).mpr a4)⟩
    · rw [testFn_mem_plaqSquare]
      simp only [Int.cast_natCast]
      exact ⟨Nat.floor_le a1, Nat.lt_floor_add_one _, Nat.floor_le a3, Nat.lt_floor_add_one _⟩

/-- The square of a plaquette of `[0, d)²` lies in the period box. -/
theorem testFn_plaqSquare_subset_periodBox {d : ℕ} {x : ℕ × ℕ} (hx : x ∈ range d ×ˢ range d) :
    plaqSquare (x.1 : ℤ) (x.2 : ℤ) ⊆ periodBox (d : ℝ) := by
  intro z hz
  rw [← testFn_iUnion_plaqSquare d]
  exact Set.mem_iUnion₂.mpr ⟨x, hx, hz⟩

/-- The period box is bounded. -/
theorem testFn_periodBox_subset {D : ℝ} : periodBox D ⊆ Metric.closedBall (0 : ℂ) (2 * D) := by
  intro z hz
  rw [testFn_mem_periodBox] at hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [mem_closedBall_zero_iff]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h1, abs_of_nonneg h3] at h
  linarith

/-- The sum of the plaquette averages over `[0, d)²` is the integral over the period box. -/
theorem testFn_sum_plaqAvg_eq_integral (d : ℕ) {ψ : ℂ → ℝ} (hψ : IntegrableOn ψ (periodBox (d : ℝ))) :
    ∑ q ∈ range d, ∑ r ∈ range d, plaqAvg ψ q r = ∫ z in periodBox (d : ℝ), ψ z := by
  have hdisj : Set.Pairwise (↑(range d ×ˢ range d) : Set (ℕ × ℕ))
      (Function.onFun Disjoint fun x : ℕ × ℕ => plaqSquare (x.1 : ℤ) (x.2 : ℤ)) :=
    fun x _ y _ hxy => testFn_plaqSquare_disjoint hxy
  have hint : ∀ x ∈ range d ×ˢ range d, IntegrableOn ψ (plaqSquare (x.1 : ℤ) (x.2 : ℤ)) :=
    fun x hx => hψ.mono_set (testFn_plaqSquare_subset_periodBox hx)
  have h2 : ∫ z in ⋃ x ∈ range d ×ˢ range d, plaqSquare (x.1 : ℤ) (x.2 : ℤ), ψ z =
      ∑ x ∈ range d ×ˢ range d, ∫ z in plaqSquare (x.1 : ℤ) (x.2 : ℤ), ψ z :=
    integral_biUnion_finset (s := fun x : ℕ × ℕ => plaqSquare (x.1 : ℤ) (x.2 : ℤ))
      (range d ×ˢ range d) (fun x _ => testFn_measurableSet_plaqSquare (x.1 : ℤ) (x.2 : ℤ)) hdisj hint
  have h1 : ∑ q ∈ range d, ∑ r ∈ range d, plaqAvg ψ q r =
      ∑ x ∈ range d ×ˢ range d, ∫ z in plaqSquare (x.1 : ℤ) (x.2 : ℤ), ψ z :=
    (Finset.sum_product (range d) (range d)
      (fun x : ℕ × ℕ => ∫ z in plaqSquare (x.1 : ℤ) (x.2 : ℤ), ψ z)).symm
  rw [h1, ← h2, testFn_iUnion_plaqSquare d]

/-! ### Translation of set integrals -/

/-- Integrals over a set and over its translate agree for a function invariant under the
translation. -/
theorem testFn_setIntegral_shift (ψ : ℂ → ℝ) (v : ℂ) {s s' : Set ℂ} (hs : MeasurableSet s)
    (hs' : MeasurableSet s') (hmem : ∀ z, z + v ∈ s' ↔ z ∈ s) (hψ : ∀ z, ψ (z + v) = ψ z) :
    ∫ z in s', ψ z = ∫ z in s, ψ z := by
  have hind : ∀ z, s'.indicator ψ (z + v) = s.indicator ψ z := by
    intro z
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem ((hmem z).mpr hz), Set.indicator_of_mem hz, hψ]
    · rw [Set.indicator_of_notMem (fun h => hz ((hmem z).mp h)), Set.indicator_of_notMem hz]
  calc ∫ z in s', ψ z = ∫ z, s'.indicator ψ z := (integral_indicator hs').symm
    _ = ∫ z, s'.indicator ψ (z + v) := (integral_add_right_eq_self (s'.indicator ψ) v).symm
    _ = ∫ z, s.indicator ψ z := by
        first
          | exact congrArg (fun f : ℂ → ℝ => ∫ z, f z) (funext hind)
          | (congr 1; funext z; exact hind z)
    _ = ∫ z in s, ψ z := integral_indicator hs

/-- Translating by `d` in the first index. -/
theorem testFn_shift_mem_q (d : ℕ) (q r : ℤ) (z : ℂ) :
    z + latticePt (d : ℝ) 1 0 ∈ plaqSquare (q + d) r ↔ z ∈ plaqSquare q r := by
  have hre : (latticePt (d : ℝ) 1 0).re = (d : ℝ) := by
    first
      | (show (d : ℝ) * ((1 : ℤ) : ℝ) = (d : ℝ); norm_num)
      | simp [latticePt]
  have him : (latticePt (d : ℝ) 1 0).im = 0 := by
    first
      | (show (d : ℝ) * ((0 : ℤ) : ℝ) = 0; norm_num)
      | simp [latticePt]
  have hq : (((q + (d : ℤ) : ℤ)) : ℝ) = (q : ℝ) + (d : ℝ) := by
    first
      | rw [Int.cast_add, Int.cast_natCast]
      | (push_cast; ring)
      | push_cast
  rw [testFn_mem_plaqSquare, testFn_mem_plaqSquare, Complex.add_re, Complex.add_im, hre, him,
    add_zero, hq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Translating by `d` in the second index. -/
theorem testFn_shift_mem_r (d : ℕ) (q r : ℤ) (z : ℂ) :
    z + latticePt (d : ℝ) 0 1 ∈ plaqSquare q (r + d) ↔ z ∈ plaqSquare q r := by
  have hre : (latticePt (d : ℝ) 0 1).re = 0 := by
    first
      | (show (d : ℝ) * ((0 : ℤ) : ℝ) = 0; norm_num)
      | simp [latticePt]
  have him : (latticePt (d : ℝ) 0 1).im = (d : ℝ) := by
    first
      | (show (d : ℝ) * ((1 : ℤ) : ℝ) = (d : ℝ); norm_num)
      | simp [latticePt]
  have hr : (((r + (d : ℤ) : ℤ)) : ℝ) = (r : ℝ) + (d : ℝ) := by
    first
      | rw [Int.cast_add, Int.cast_natCast]
      | (push_cast; ring)
      | push_cast
  rw [testFn_mem_plaqSquare, testFn_mem_plaqSquare, Complex.add_re, Complex.add_im, hre, him,
    add_zero, hr]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### The epochs -/

/-- The inner radius of a swept annulus is positive. -/
theorem testFn_inner_pos {D R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs D R T B) {k : ℕ}
    (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) : 0 < E.ρ k S * E.t k :=
  mul_pos (E.ρ_pos k hk S hS) (lt_of_lt_of_le one_pos (E.one_le_t hk.le))

/-- The inner radius is at most the outer radius. -/
theorem testFn_inner_le_outer {D R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs D R T B) {k : ℕ}
    (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) :
    E.ρ k S * E.t k ≤ E.ρ k S * E.t (k + 1) :=
  mul_le_mul_of_nonneg_left (E.t_mono k hk) (E.ρ_pos k hk S hS).le

/-- `log (t_{k+1} / t_k) ≥ 0`. -/
theorem testFn_log_ratio_nonneg {D R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs D R T B) {k : ℕ}
    (hk : k < E.K) : 0 ≤ Real.log (E.t (k + 1) / E.t k) := by
  have h0 : 0 < E.t k := lt_of_lt_of_le one_pos (E.one_le_t hk.le)
  exact Real.log_nonneg ((one_le_div h0).mpr (E.t_mono k hk))

/-- Every plaquette of `B` lies in a block of every epoch. -/
theorem testFn_exists_block {D R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs D R T B) {k : ℕ}
    (hk : k < E.K) {p : ℕ × ℕ} (hp : p ∈ B) : ∃ S ∈ E.P k, p ∈ S := by
  have hcov := E.part_cover k hk
  rw [← hcov] at hp
  obtain ⟨S, hS, hpS⟩ := Finset.mem_biUnion.mp hp
  exact ⟨S, hS, hpS⟩

/-- Blocks are subsets of `B`. -/
theorem testFn_subset_of_mem {D R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs D R T B) {k : ℕ}
    (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) : S ⊆ B := by
  have hcov := E.part_cover k hk
  intro x hx
  rw [← hcov]
  exact Finset.mem_biUnion.mpr ⟨S, hS, hx⟩

/-- Two plaquettes of `B` with centres at torus distance `< 20` lie in the same blocks. -/
theorem testFn_mem_of_close {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d)
    (E : GrowthEpochs d R T B) {k : ℕ} (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k)
    {p p' : ℕ × ℕ} (hp' : p' ∈ B) (hpp : torusDist d (plaqCenter p) (plaqCenter p') < 20)
    (hpS : p ∈ S) : p' ∈ S := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_contra hp'S
  obtain ⟨S', hS', hp'S'⟩ := testFn_exists_block E hk hp'
  have hne : S ≠ S' := by
    intro h
    apply hp'S
    rw [h]
    exact hp'S'
  have hdisj := E.disj k hk S hS S' hS' hne
  have hdisj' : E.ρ k S * E.t (k + 1) + E.ρ k S' * E.t (k + 1) ≤
      torusDist d (E.c k S) (E.c k S') := by
    rw [← add_mul]
    exact hdisj
  have hm := E.margin k hk S hS p hpS
  have hm' := E.margin k hk S' hS' p' hp'S'
  have ht1 := torusDist_triangle hdR (E.c k S) (plaqCenter p) (E.c k S')
  have ht2 := torusDist_triangle hdR (plaqCenter p) (plaqCenter p') (E.c k S')
  have hc1 := torusDist_comm hdR (E.c k S) (plaqCenter p)
  have hmono := testFn_inner_le_outer E hk hS
  have hmono' := testFn_inner_le_outer E hk hS'
  linarith

/-- The same, as an equivalence. -/
theorem testFn_mem_iff_of_close {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d)
    (E : GrowthEpochs d R T B) {k : ℕ} (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k)
    {p p' : ℕ × ℕ} (hp : p ∈ B) (hp' : p' ∈ B)
    (hpp : torusDist d (plaqCenter p) (plaqCenter p') < 20) : p ∈ S ↔ p' ∈ S := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpp' : torusDist d (plaqCenter p') (plaqCenter p) < 20 := by
    rw [torusDist_comm hdR]
    exact hpp
  exact ⟨testFn_mem_of_close hd E hk hS hp' hpp, testFn_mem_of_close hd E hk hS hp hpp'⟩

/-! ### The value of `growthPsi` on the square of a plaquette of `B` -/

/-- Epoch-`k` part of the value of `growthPsi` on the square of `p`. -/
def testFn_epochVal {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (ζ : ℤ × ℤ → ℂ) (k : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ S ∈ E.P k, blockCharge d ζ S * (if p ∈ S then Real.log (E.t (k + 1) / E.t k) else 0)

/-- The value of `growthPsi` on the square of `p ∈ B`: `∑_k Q_{S_k(p)} log (t_{k+1}/t_k)`. -/
def testFn_val {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (ζ : ℤ × ℤ → ℂ) (p : ℕ × ℕ) : ℝ :=
  ∑ k ∈ range E.K, testFn_epochVal E ζ k p

/-- On the square of `p ∈ B`, the radial logarithm of the ball `(k, S)` is `log (t_{k+1}/t_k)`
if `p ∈ S` and `0` otherwise. -/
theorem testFn_radLog_on_square {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d)
    (E : GrowthEpochs d R T B) {k : ℕ} (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k)
    {p : ℕ × ℕ} (hp : p ∈ B) {z : ℂ} (hz : z ∈ plaqSquare p.1 p.2) :
    radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z =
      if p ∈ S then Real.log (E.t (k + 1) / E.t k) else 0 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hz1 : torusDist d z (plaqCenter p) ≤ 1 := torusDist_le_one_of_mem_plaqSquare hdR hz
  have ha := testFn_inner_pos E hk hS
  have hab := testFn_inner_le_outer E hk hS
  by_cases hpS : p ∈ S
  · rw [if_pos hpS]
    have hm := E.margin k hk S hS p hpS
    have htri := torusDist_triangle hdR z (plaqCenter p) (E.c k S)
    have hle : torusDist d z (E.c k S) ≤ E.ρ k S * E.t k := by linarith
    rw [radLog_of_le hab hle, mul_div_mul_left _ _ (E.ρ_pos k hk S hS).ne']
  · rw [if_neg hpS]
    obtain ⟨S', hS', hpS'⟩ := testFn_exists_block E hk hp
    have hne : S' ≠ S := by
      intro h
      apply hpS
      rw [← h]
      exact hpS'
    have hdisj := E.disj k hk S' hS' S hS hne
    have hdisj' : E.ρ k S' * E.t (k + 1) + E.ρ k S * E.t (k + 1) ≤
        torusDist d (E.c k S') (E.c k S) := by
      rw [← add_mul]
      exact hdisj
    have hm := E.margin k hk S' hS' p hpS'
    have ht1 := torusDist_triangle hdR z (plaqCenter p) (E.c k S')
    have ht2 := torusDist_triangle hdR (E.c k S') z (E.c k S)
    have hc := torusDist_comm hdR (E.c k S') z
    have hmono := testFn_inner_le_outer E hk hS'
    have hge : E.ρ k S * E.t (k + 1) ≤ torusDist d z (E.c k S) := by linarith
    exact radLog_of_ge ha hab hge

/-- `growthPsi` is constant on the square of a plaquette of `B`. -/
theorem testFn_growthPsi_eq_val {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (E : GrowthEpochs d R T B) {p : ℕ × ℕ} (hp : p ∈ B) {z : ℂ}
    (hz : z ∈ plaqSquare p.1 p.2) : growthPsi E ζ z = testFn_val E ζ p := by
  unfold growthPsi testFn_val testFn_epochVal
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun S hS => ?_
  rw [testFn_radLog_on_square hd E (Finset.mem_range.mp hk) hS hp hz]

/-- The average of `growthPsi` over the square of `p ∈ B` is its value there. -/
theorem testFn_plaqAvg_eq_val {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (E : GrowthEpochs d R T B) {p : ℕ × ℕ} (hp : p ∈ B) :
    plaqAvg (growthPsi E ζ) p.1 p.2 = testFn_val E ζ p := by
  unfold plaqAvg
  rw [setIntegral_congr_fun (testFn_measurableSet_plaqSquare (p.1 : ℤ) (p.2 : ℤ))
      (fun z hz => testFn_growthPsi_eq_val (ζ := ζ) hd E hp hz),
    setIntegral_const, testFn_volumeReal_plaqSquare, one_smul]

/-- **Close bad plaquettes have equal averages.** Two plaquettes of `B` whose centres are at torus
distance `< 20` have the same plaquette average of `growthPsi`. -/
theorem plaqAvg_growthPsi_eq_of_close {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) {p p' : ℕ × ℕ}
    (hp : p ∈ B) (hp' : p' ∈ B) (hpp : torusDist d (plaqCenter p) (plaqCenter p') < 20) :
    plaqAvg (growthPsi E ζ) p.1 p.2 = plaqAvg (growthPsi E ζ) p'.1 p'.2 := by
  rw [testFn_plaqAvg_eq_val hd E hp, testFn_plaqAvg_eq_val hd E hp']
  unfold testFn_val testFn_epochVal
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun S hS => ?_
  have hiff := testFn_mem_iff_of_close hd E (Finset.mem_range.mp hk) hS hp hp' hpp
  by_cases h : p ∈ S
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-! ### Periodicity -/

/-- `growthPsi` is periodic under the lattice `dℤ + dℤ i`. -/
theorem testFn_growthPsi_add_latticePt {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d)
    (E : GrowthEpochs d R T B) (ζ : ℤ × ℤ → ℂ) (m₁ m₂ : ℤ) (z : ℂ) :
    growthPsi E ζ (z + latticePt (d : ℝ) m₁ m₂) = growthPsi E ζ z := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold growthPsi
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => ?_
  rw [radLog_add_latticePt hdR]

/-- **Periodicity in the first index.** -/
theorem plaqAvg_growthPsi_add_period_q {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) (q r : ℤ) :
    plaqAvg (growthPsi E ζ) (q + d) r = plaqAvg (growthPsi E ζ) q r :=
  testFn_setIntegral_shift (growthPsi E ζ) (latticePt (d : ℝ) 1 0)
    (testFn_measurableSet_plaqSquare q r) (testFn_measurableSet_plaqSquare (q + d) r)
    (testFn_shift_mem_q d q r) (testFn_growthPsi_add_latticePt hd E ζ 1 0)

/-- **Periodicity in the second index.** -/
theorem plaqAvg_growthPsi_add_period_r {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) (q r : ℤ) :
    plaqAvg (growthPsi E ζ) q (r + d) = plaqAvg (growthPsi E ζ) q r :=
  testFn_setIntegral_shift (growthPsi E ζ) (latticePt (d : ℝ) 0 1)
    (testFn_measurableSet_plaqSquare q r) (testFn_measurableSet_plaqSquare q (r + d))
    (testFn_shift_mem_r d q r) (testFn_growthPsi_add_latticePt hd E ζ 0 1)

/-! ### The pairing with the charges -/

/-- One block: `∑_{x ∈ B} Q_S [x ∈ S] c n_x = c Q_S²` for `S ⊆ B`. -/
theorem testFn_block_sum {d : ℕ} (ζ : ℤ × ℤ → ℂ) {B S : Finset (ℕ × ℕ)} (hSB : S ⊆ B) (c : ℝ) :
    ∑ x ∈ B, blockCharge d ζ S * (if x ∈ S then c else 0) * (plaquetteCharge d ζ x.1 x.2 : ℝ) =
      c * blockCharge d ζ S ^ 2 := by
  have h1 : ∀ x ∈ B, blockCharge d ζ S * (if x ∈ S then c else 0) *
      (plaquetteCharge d ζ x.1 x.2 : ℝ) =
      if x ∈ S then blockCharge d ζ S * c * (plaquetteCharge d ζ x.1 x.2 : ℝ) else 0 := by
    intro x _
    by_cases hx : x ∈ S
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSB,
    ← Finset.mul_sum]
  have hQ : ∑ x ∈ S, (plaquetteCharge d ζ x.1 x.2 : ℝ) = blockCharge d ζ S := rfl
  rw [hQ]
  ring

/-- One epoch: the epoch-`k` values paired with the charges give `log (t_{k+1}/t_k) ∑_S Q_S²`. -/
theorem testFn_epoch_sum {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (ζ : ℤ × ℤ → ℂ) {k : ℕ} (hk : k < E.K) :
    ∑ x ∈ B, testFn_epochVal E ζ k x * (plaquetteCharge d ζ x.1 x.2 : ℝ) =
      Real.log (E.t (k + 1) / E.t k) * ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 := by
  calc ∑ x ∈ B, testFn_epochVal E ζ k x * (plaquetteCharge d ζ x.1 x.2 : ℝ)
      = ∑ x ∈ B, ∑ S ∈ E.P k, blockCharge d ζ S *
          (if x ∈ S then Real.log (E.t (k + 1) / E.t k) else 0) *
            (plaquetteCharge d ζ x.1 x.2 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold testFn_epochVal
        rw [Finset.sum_mul]
    _ = ∑ S ∈ E.P k, ∑ x ∈ B, blockCharge d ζ S *
          (if x ∈ S then Real.log (E.t (k + 1) / E.t k) else 0) *
            (plaquetteCharge d ζ x.1 x.2 : ℝ) := Finset.sum_comm
    _ = ∑ S ∈ E.P k, Real.log (E.t (k + 1) / E.t k) * blockCharge d ζ S ^ 2 :=
        Finset.sum_congr rfl fun S hS => testFn_block_sum ζ (testFn_subset_of_mem E hk hS) _
    _ = Real.log (E.t (k + 1) / E.t k) * ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 := by
        rw [Finset.mul_sum]

/-- `∑_{x ∈ B} (value at x) n_x = L`. -/
theorem testFn_sum_val_mul_charge {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (ζ : ℤ × ℤ → ℂ) :
    ∑ x ∈ B, testFn_val E ζ x * (plaquetteCharge d ζ x.1 x.2 : ℝ) = growthL E ζ := by
  calc ∑ x ∈ B, testFn_val E ζ x * (plaquetteCharge d ζ x.1 x.2 : ℝ)
      = ∑ x ∈ B, ∑ k ∈ range E.K, testFn_epochVal E ζ k x * (plaquetteCharge d ζ x.1 x.2 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold testFn_val
        rw [Finset.sum_mul]
    _ = ∑ k ∈ range E.K, ∑ x ∈ B, testFn_epochVal E ζ k x * (plaquetteCharge d ζ x.1 x.2 : ℝ) :=
        Finset.sum_comm
    _ = ∑ k ∈ range E.K, Real.log (E.t (k + 1) / E.t k) * ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 :=
        Finset.sum_congr rfl fun k hk => testFn_epoch_sum E ζ (Finset.mem_range.mp hk)
    _ = growthL E ζ := rfl

/-- **`∑_p Ψ_p n_p = L`** when the charge vanishes off `B` (and `B ⊆ range d ×ˢ range d`). -/
theorem sum_plaqAvg_mul_charge {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B)
    (hBsub : B ⊆ range d ×ˢ range d)
    (hB : ∀ q < d, ∀ r < d, (q, r) ∉ B → plaquetteCharge d ζ q r = 0) :
    ∑ q ∈ range d, ∑ r ∈ range d, plaqAvg (growthPsi E ζ) q r * (plaquetteCharge d ζ q r : ℝ) =
      growthL E ζ := by
  have h1 : ∑ q ∈ range d, ∑ r ∈ range d,
      plaqAvg (growthPsi E ζ) q r * (plaquetteCharge d ζ q r : ℝ) =
      ∑ x ∈ range d ×ˢ range d,
        plaqAvg (growthPsi E ζ) x.1 x.2 * (plaquetteCharge d ζ x.1 x.2 : ℝ) :=
    (Finset.sum_product (range d) (range d) (fun x : ℕ × ℕ =>
      plaqAvg (growthPsi E ζ) x.1 x.2 * (plaquetteCharge d ζ x.1 x.2 : ℝ))).symm
  have h2 : ∑ x ∈ B, plaqAvg (growthPsi E ζ) x.1 x.2 * (plaquetteCharge d ζ x.1 x.2 : ℝ) =
      ∑ x ∈ range d ×ˢ range d,
        plaqAvg (growthPsi E ζ) x.1 x.2 * (plaquetteCharge d ζ x.1 x.2 : ℝ) := by
    refine Finset.sum_subset hBsub fun x hx hxB => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have hxB' : (x.1, x.2) ∉ B := by
      first
        | exact hxB
        | simpa using hxB
    have hz : plaquetteCharge d ζ (x.1 : ℤ) (x.2 : ℤ) = 0 :=
      hB x.1 (Finset.mem_range.mp hx1) x.2 (Finset.mem_range.mp hx2) hxB'
    rw [hz, Int.cast_zero, mul_zero]
  have h3 : ∑ x ∈ B, plaqAvg (growthPsi E ζ) x.1 x.2 * (plaquetteCharge d ζ x.1 x.2 : ℝ) =
      ∑ x ∈ B, testFn_val E ζ x * (plaquetteCharge d ζ x.1 x.2 : ℝ) :=
    Finset.sum_congr rfl fun x hx => by rw [testFn_plaqAvg_eq_val hd E hx]
  rw [h1, ← h2, h3]
  exact testFn_sum_val_mul_charge E ζ

/-! ### The total average -/

/-- Integer-valued reals satisfy `|m| ≤ m²`. -/
theorem testFn_abs_le_sq_int (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : |m| ≤ |m| ^ 2 := int_le_sq |m|
  rw [sq_abs] at h
  have h' : ((|m| : ℤ) : ℝ) ≤ ((m ^ 2 : ℤ) : ℝ) := Int.cast_le.mpr h
  rw [Int.cast_abs, Int.cast_pow] at h'
  exact h'

/-- A block charge is the cast of an integer. -/
theorem testFn_blockCharge_eq_cast (d : ℕ) (ζ : ℤ × ℤ → ℂ) (S : Finset (ℕ × ℕ)) :
    blockCharge d ζ S = ((∑ p ∈ S, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) : ℤ) : ℝ) := by
  first
    | exact (Int.cast_sum _ _).symm
    | (unfold blockCharge; rw [Int.cast_sum])
    | simp [blockCharge]

/-- `|Q_S| ≤ Q_S²`. -/
theorem testFn_abs_blockCharge_le (d : ℕ) (ζ : ℤ × ℤ → ℂ) (S : Finset (ℕ × ℕ)) :
    |blockCharge d ζ S| ≤ blockCharge d ζ S ^ 2 := by
  rw [testFn_blockCharge_eq_cast]
  exact testFn_abs_le_sq_int _

/-- Elementary bound for one term. -/
theorem testFn_abs_mul_le {Q I b R L : ℝ} (hQ : |Q| ≤ Q ^ 2) (hI0 : 0 ≤ I)
    (hI : I ≤ Real.pi * b ^ 2 * L) (hb0 : 0 ≤ b) (hbR : b ≤ R) (hL : 0 ≤ L) :
    |Q * I| ≤ Real.pi * R ^ 2 * (L * Q ^ 2) := by
  have hb2 : b ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hb0 hbR 2
  have h1 : I ≤ Real.pi * R ^ 2 * L :=
    hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 Real.pi_pos.le) hL)
  have h2 : |Q| * I ≤ Q ^ 2 * (Real.pi * R ^ 2 * L) := mul_le_mul hQ h1 hI0 (sq_nonneg Q)
  rw [abs_mul, abs_of_nonneg hI0]
  calc |Q| * I ≤ Q ^ 2 * (Real.pi * R ^ 2 * L) := h2
    _ = Real.pi * R ^ 2 * (L * Q ^ 2) := by ring

/-- The radial logarithm is integrable on the period box. -/
theorem testFn_integrableOn_radLog {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (c : ℂ) :
    IntegrableOn (radLog (d : ℝ) a b c) (periodBox (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK : IntegrableOn (radLog (d : ℝ) a b c) (Metric.closedBall (0 : ℂ) (2 * (d : ℝ))) :=
    (continuous_radLog hdR ha c).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact hK.mono_set testFn_periodBox_subset

/-- `growthPsi` is integrable on the period box. -/
theorem testFn_integrableOn_growthPsi {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d)
    (E : GrowthEpochs d R T B) (ζ : ℤ × ℤ → ℂ) :
    IntegrableOn (growthPsi E ζ) (periodBox (d : ℝ)) := by
  have h : Integrable (fun z => ∑ k ∈ range E.K, ∑ S ∈ E.P k, blockCharge d ζ S *
      radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z)
      ((volume : Measure ℂ).restrict (periodBox (d : ℝ))) := by
    refine integrable_finsetSum _ fun k hk => ?_
    refine integrable_finsetSum _ fun S hS => ?_
    exact Integrable.const_mul
      (testFn_integrableOn_radLog hd (testFn_inner_pos E (Finset.mem_range.mp hk) hS) _) _
  exact h

/-- The integral of `growthPsi` over the period box, term by term. -/
theorem testFn_integral_growthPsi {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d)
    (E : GrowthEpochs d R T B) (ζ : ℤ × ℤ → ℂ) :
    ∫ z in periodBox (d : ℝ), growthPsi E ζ z = ∑ k ∈ range E.K, ∑ S ∈ E.P k,
      blockCharge d ζ S * ∫ z in periodBox (d : ℝ),
        radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z := by
  have hterm : ∀ k ∈ range E.K, ∀ S ∈ E.P k, Integrable (fun z => blockCharge d ζ S *
      radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z)
      ((volume : Measure ℂ).restrict (periodBox (d : ℝ))) := fun k hk S hS =>
    Integrable.const_mul
      (testFn_integrableOn_radLog hd (testFn_inner_pos E (Finset.mem_range.mp hk) hS) _) _
  have hepoch : ∀ k ∈ range E.K, Integrable (fun z => ∑ S ∈ E.P k, blockCharge d ζ S *
      radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z)
      ((volume : Measure ℂ).restrict (periodBox (d : ℝ))) := fun k hk =>
    integrable_finsetSum _ (hterm k hk)
  calc ∫ z in periodBox (d : ℝ), growthPsi E ζ z
      = ∫ z in periodBox (d : ℝ), ∑ k ∈ range E.K, ∑ S ∈ E.P k, blockCharge d ζ S *
          radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z := rfl
    _ = ∑ k ∈ range E.K, ∫ z in periodBox (d : ℝ), ∑ S ∈ E.P k, blockCharge d ζ S *
          radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z :=
        integral_finsetSum _ hepoch
    _ = ∑ k ∈ range E.K, ∑ S ∈ E.P k, ∫ z in periodBox (d : ℝ), blockCharge d ζ S *
          radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z :=
        Finset.sum_congr rfl fun k hk => integral_finsetSum _ (hterm k hk)
    _ = ∑ k ∈ range E.K, ∑ S ∈ E.P k, blockCharge d ζ S * ∫ z in periodBox (d : ℝ),
          radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => integral_const_mul _ _

/-- One term of the integral: `|Q_S ∫ radLog| ≤ π R² log (t_{k+1}/t_k) Q_S²`. -/
theorem testFn_abs_term_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ} (hd : 0 < d)
    (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) {k : ℕ} (hk : k < E.K)
    {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) :
    |blockCharge d ζ S * ∫ z in periodBox (d : ℝ),
        radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z| ≤
      Real.pi * R ^ 2 * (Real.log (E.t (k + 1) / E.t k) * blockCharge d ζ S ^ 2) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ha := testFn_inner_pos E hk hS
  have hab := testFn_inner_le_outer E hk hS
  have hbR : E.ρ k S * E.t (k + 1) ≤ R := E.rad k hk S hS
  have hb4 : 4 * (E.ρ k S * E.t (k + 1)) ≤ (d : ℝ) := by linarith
  have hb0 : 0 ≤ E.ρ k S * E.t (k + 1) := (lt_of_lt_of_le ha hab).le
  have hI0 : 0 ≤ ∫ z in periodBox (d : ℝ),
      radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z :=
    integral_nonneg fun z => radLog_nonneg ha hab (E.c k S) z
  have hI := integral_radLog_le hdR ha hab hb4 (E.c k S)
  have hlog : Real.log (E.ρ k S * E.t (k + 1) / (E.ρ k S * E.t k)) =
      Real.log (E.t (k + 1) / E.t k) := by
    rw [mul_div_mul_left _ _ (E.ρ_pos k hk S hS).ne']
  rw [hlog] at hI
  exact testFn_abs_mul_le (testFn_abs_blockCharge_le d ζ S) hI0 hI hb0 hbR
    (testFn_log_ratio_nonneg E hk)

/-- **`|∑_p Ψ_p| ≤ π R² L`.** -/
theorem abs_sum_plaqAvg_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) :
    |∑ q ∈ range d, ∑ r ∈ range d, plaqAvg (growthPsi E ζ) q r| ≤
      Real.pi * R ^ 2 * growthL E ζ := by
  rw [testFn_sum_plaqAvg_eq_integral d (testFn_integrableOn_growthPsi hd E ζ),
    testFn_integral_growthPsi hd E ζ]
  calc |∑ k ∈ range E.K, ∑ S ∈ E.P k, blockCharge d ζ S * ∫ z in periodBox (d : ℝ),
          radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z|
      ≤ ∑ k ∈ range E.K, |∑ S ∈ E.P k, blockCharge d ζ S * ∫ z in periodBox (d : ℝ),
          radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range E.K, ∑ S ∈ E.P k, |blockCharge d ζ S * ∫ z in periodBox (d : ℝ),
          radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z| :=
        Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range E.K, ∑ S ∈ E.P k,
          Real.pi * R ^ 2 * (Real.log (E.t (k + 1) / E.t k) * blockCharge d ζ S ^ 2) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun S hS =>
          testFn_abs_term_le hd hR4 E (Finset.mem_range.mp hk) hS
    _ = Real.pi * R ^ 2 * growthL E ζ := by
        unfold growthL
        simp only [Finset.mul_sum]

/-! ### `L ≥ log T` -/

/-- The logarithms of the time ratios telescope to `log T`. -/
theorem testFn_sum_log_ratio {D R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs D R T B) :
    ∑ k ∈ range E.K, Real.log (E.t (k + 1) / E.t k) = Real.log T := by
  have h : ∀ k ∈ range E.K, Real.log (E.t (k + 1) / E.t k) =
      Real.log (E.t (k + 1)) - Real.log (E.t k) := by
    intro k hk
    have hk' : k < E.K := Finset.mem_range.mp hk
    have h0 : 0 < E.t k := lt_of_lt_of_le one_pos (E.one_le_t hk'.le)
    have h1 : 0 < E.t (k + 1) := lt_of_lt_of_le one_pos (E.one_le_t (by omega))
    exact Real.log_div h1.ne' h0.ne'
  have htel : ∑ k ∈ range E.K, (Real.log (E.t (k + 1)) - Real.log (E.t k)) =
      Real.log (E.t E.K) - Real.log (E.t 0) :=
    Finset.sum_range_sub (fun k => Real.log (E.t k)) E.K
  rw [Finset.sum_congr rfl h, htel, E.t_K, E.t_zero, Real.log_one, sub_zero]

/-- In every epoch, `∑_S Q_S² ≥ 1` when the charges of `B` sum to one. -/
theorem testFn_one_le_sum_sq {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (ζ : ℤ × ℤ → ℂ) {k : ℕ} (hk : k < E.K)
    (htot : ∑ p ∈ B, (plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) : ℝ) = 1) :
    1 ≤ ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (↑(E.P k) : Set (Finset (ℕ × ℕ))) id := by
    intro S hS S' hS' hne
    exact E.part_disj k hk S hS S' hS' hne
  have hsumZ : ∑ p ∈ B, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) = 1 := by
    have h : ((∑ p ∈ B, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      rw [Int.cast_sum, Int.cast_one]
      exact htot
    first
      | exact Int.cast_injective h
      | exact_mod_cast h
  have hbu : ∑ p ∈ (E.P k).biUnion id, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) =
      ∑ S ∈ E.P k, ∑ p ∈ id S, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) :=
    Finset.sum_biUnion hdisj
  rw [E.part_cover k hk] at hbu
  have hblocks : ∑ S ∈ E.P k, ∑ p ∈ S, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) = 1 :=
    hbu.symm.trans hsumZ
  have h1 : (1 : ℤ) ≤ ∑ S ∈ E.P k, (∑ p ∈ S, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ)) ^ 2 :=
    one_le_sum_sq_of_sum_eq_one (E.P k)
      (fun S => ∑ p ∈ S, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ)) hblocks
  have h2 : ((∑ S ∈ E.P k, (∑ p ∈ S, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ)) ^ 2 : ℤ) : ℝ) =
      ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Int.cast_pow, testFn_blockCharge_eq_cast]
  have h3 : ((1 : ℤ) : ℝ) ≤
      ((∑ S ∈ E.P k, (∑ p ∈ S, plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ)) ^ 2 : ℤ) : ℝ) :=
    Int.cast_le.mpr h1
  rw [h2, Int.cast_one] at h3
  exact h3

/-- **`L ≥ log T`** when the charges of `B` sum to one. -/
theorem log_le_growthL {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B)
    (htot : ∑ p ∈ B, (plaquetteCharge d ζ (p.1 : ℤ) (p.2 : ℤ) : ℝ) = 1) :
    Real.log T ≤ growthL E ζ := by
  calc Real.log T = ∑ k ∈ range E.K, Real.log (E.t (k + 1) / E.t k) :=
        (testFn_sum_log_ratio E).symm
    _ ≤ growthL E ζ := by
        unfold growthL
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k < E.K := Finset.mem_range.mp hk
        exact le_mul_of_one_le_right (testFn_log_ratio_nonneg E hk')
          (testFn_one_le_sum_sq E ζ hk' htot)

end BLT

end

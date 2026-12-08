module

public import BLTAudit.GrowthTestFunction

@[expose] public section

/-!
# M7. The Dirichlet bound `∑ X² ≤ 2π L` for the ball-growth test function

Roadmap section M ([HLζ] by discrete duality), item M7. For an epoch structure
`E : GrowthEpochs d R T B` of the ball growth (M4) with `0 < d` and `4 R < d`, let
`ψ = growthPsi E ζ` be the test function of M6 and `Ψ q r = plaqAvg ψ q r` its plaquette averages.
The edge differences are `X^q_{q,r} = Ψ(q, r) − Ψ(q, r − 1)` and `X^r_{q,r} = Ψ(q − 1, r) − Ψ(q, r)`.
This file proves

* `sum_sq_plaqAvg_diff_le`: `∑_{q, r < d} ((X^q_{q,r})² + (X^r_{q,r})²) ≤ 2π · growthL E ζ`.

Steps (all helpers carry the prefix `dirichlet_`):

* generic measure theory: integrability of bounded measurable functions on sets of finite measure,
  `(∫ f)² ≤ ∫ f²` for a measure of total mass `1` (`dirichlet_sq_integral_le`), translation of set
  integrals (`dirichlet_setIntegral_comp_add`), the plaquette squares (measurable, of measure `1`,
  tiling the period box: `dirichlet_sum_setIntegral_plaqSquare`), and translation invariance of the
  integral over the period box of a bounded measurable `latticePt`-periodic function
  (`dirichlet_integral_periodBox_add`, via `Complex.measurableEquivRealProd`, Fubini on
  `[0, D)²` and `Function.Periodic.intervalIntegral_add_eq`);
* `Ψ(q, r) − Ψ(q, r − 1) = ∫_{square (q, r)} (ψ z − ψ (z − i))` and
  `Ψ(q, r) − Ψ(q − 1, r) = ∫_{square (q, r)} (ψ z − ψ (z − 1))` (`dirichlet_plaqAvg_sub_r/q`);
* FTC on unit segments (`radLog_add_unitDir_sub` of M5) and linearity:
  `ψ (w + u_j) − ψ w = ∫_{(0,1]} G_j (w + s u_j) ds` with `G_j = ∑_{k,S} Q_S ∂_j radLog_{k,S}`
  (`dirichlet_psi_diff_eq`); pointwise `G_j² = H_j := ∑_{k,S} Q_S² (∂_j radLog_{k,S})²` because at
  most one term is nonzero (`GrowthEpochs.annuli_disjoint` of M4; `dirichlet_grad_sq_eq`);
* `∑_{q,r} (∫_{square} D)² ≤ ∫_{period box} D² ≤ ∫_{period box} ∫_{(0,1]} H_j (z − u_j + s u_j)
  = ∫_{period box} H_j` (Cauchy–Schwarz, tiling, Tonelli/Fubini, periodicity;
  `dirichlet_sum_sq_le_density`);
* `∫ (H_0 + H_1) = ∑_{k,S} Q_S² · 2π log (t_{k+1}/t_k) = 2π L` (`integral_radLogGrad_sq` of M5;
  `dirichlet_density_total`).

Not proved here: the identity `∑_p Ψ_p n_p = L`, the bound `|∑_p Ψ_p| ≤ π R² L` and `L ≥ log T`
(M6), the discrete Stokes identity and the energy bound against a dual field (M8), the existence of
the ball growth (M4), and the assembly of these into the hypothesis of `lower_bound_arithmetic`.
This file proves nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open MeasureTheory
open scoped ENNReal

/-! ### Generic measure-theoretic helpers -/

/-- A bounded measurable real function is integrable on a set of finite measure. -/
theorem dirichlet_integrable_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {s : Set X} (hs : μ s ≠ ∞) :
    Integrable f (μ.restrict s) :=
  Measure.integrableOn_of_bounded (M := C) hs hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs (f x)).le.trans (hC x))

/-- `x² ≤ C²` from `|x| ≤ C`. -/
theorem dirichlet_sq_le_of_abs_le {x C : ℝ} (h : |x| ≤ C) : x ^ 2 ≤ C ^ 2 :=
  sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

/-- `|x²| ≤ C²` from `|x| ≤ C`. -/
theorem dirichlet_abs_sq_le {x C : ℝ} (h : |x| ≤ C) : |x ^ 2| ≤ C ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg x)]
  exact dirichlet_sq_le_of_abs_le h

/-- Expansion of `∫ (f − m)²` for a measure of total mass `1`. -/
theorem dirichlet_integral_sub_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (hν : ν Set.univ = 1) {f : X → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) (m : ℝ) :
    ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν - 2 * m * ∫ x, f x ∂ν + m ^ 2 := by
  haveI : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
  have hreal : ν.real Set.univ = 1 := by rw [measureReal_def, hν, ENNReal.toReal_one]
  have h1 : Integrable (fun x => 2 * m * f x) ν := hf.const_mul (2 * m)
  have h2 : Integrable (fun x => f x ^ 2 - 2 * m * f x) ν := hf2.sub h1
  have h3 : Integrable (fun _ : X => m ^ 2) ν := integrable_const _
  have e : ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, (f x ^ 2 - 2 * m * f x + m ^ 2) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (show (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 by ring))
  rw [e, integral_add h2 h3, integral_sub hf2 h1, integral_const_mul, integral_const, hreal,
    one_smul]

/-- Cauchy–Schwarz (Jensen for squares): `(∫ f)² ≤ ∫ f²` for a measure of total mass `1`. -/
theorem dirichlet_sq_integral_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (hν : ν Set.univ = 1) {f : X → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  have h := dirichlet_integral_sub_sq hν hf hf2 (∫ x, f x ∂ν)
  have h0 : 0 ≤ ∫ x, (f x - ∫ y, f y ∂ν) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  nlinarith [h, h0]

/-- Translation of set integrals on `ℂ`. -/
theorem dirichlet_setIntegral_comp_add (f : ℂ → ℝ) (v : ℂ) (A : Set ℂ) :
    ∫ z in (fun z => z + v) ⁻¹' A, f (z + v) = ∫ z in A, f z := by
  first
    | exact (measurePreserving_add_right (volume : Measure ℂ) v).setIntegral_preimage_emb
        (measurableEmbedding_addRight v) f A
    | exact (measurePreserving_add_right volume v).setIntegral_preimage_emb
        (measurableEmbedding_addRight v) f A

/-- A double sum with at most one nonzero term: the square of the sum is the sum of the
squares. -/
theorem dirichlet_sq_double_sum {α β : Type*} (s : Finset α) (t : α → Finset β) (x : α → β → ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ t a, ∀ a' ∈ s, ∀ b' ∈ t a', (a ≠ a' ∨ b ≠ b') → x a b ≠ 0 →
      x a' b' ≠ 0 → False) :
    (∑ a ∈ s, ∑ b ∈ t a, x a b) ^ 2 = ∑ a ∈ s, ∑ b ∈ t a, x a b ^ 2 := by
  classical
  by_cases hex : ∃ a ∈ s, ∃ b ∈ t a, x a b ≠ 0
  · obtain ⟨a₀, ha₀, b₀, hb₀, hx₀⟩ := hex
    have hzero : ∀ a ∈ s, ∀ b ∈ t a, (a ≠ a₀ ∨ b ≠ b₀) → x a b = 0 := by
      intro a ha b hb hne
      by_contra hx
      exact h a ha b hb a₀ ha₀ b₀ hb₀ hne hx hx₀
    have key : ∀ g : α → β → ℝ, (∀ a ∈ s, ∀ b ∈ t a, x a b = 0 → g a b = 0) →
        ∑ a ∈ s, ∑ b ∈ t a, g a b = g a₀ b₀ := by
      intro g hg
      rw [Finset.sum_eq_single_of_mem a₀ ha₀]
      · rw [Finset.sum_eq_single_of_mem b₀ hb₀]
        intro b hb hne
        exact hg a₀ ha₀ b hb (hzero a₀ ha₀ b hb (Or.inr hne))
      · intro a ha hne
        exact Finset.sum_eq_zero fun b hb => hg a ha b hb (hzero a ha b hb (Or.inl hne))
    have e1 : ∑ a ∈ s, ∑ b ∈ t a, x a b = x a₀ b₀ := key x fun _ _ _ _ h0 => h0
    have e2 : ∑ a ∈ s, ∑ b ∈ t a, x a b ^ 2 = x a₀ b₀ ^ 2 :=
      key (fun a b => x a b ^ 2) fun _ _ _ _ h0 => by simp [h0]
    rw [e1, e2]
  · push_neg at hex
    have e1 : ∑ a ∈ s, ∑ b ∈ t a, x a b = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => hex a ha b hb
    have e2 : ∑ a ∈ s, ∑ b ∈ t a, x a b ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by simp [hex a ha b hb]
    simp [e1, e2]

/-! ### Plaquette squares and the period box -/

/-- Membership in a plaquette square. -/
theorem dirichlet_mem_plaqSquare {q r : ℤ} {z : ℂ} :
    z ∈ plaqSquare q r ↔ (q : ℝ) ≤ z.re ∧ z.re < q + 1 ∧ (r : ℝ) ≤ z.im ∧ z.im < r + 1 :=
  Iff.rfl

/-- Membership in the period box. -/
theorem dirichlet_mem_periodBox {D : ℝ} {z : ℂ} :
    z ∈ periodBox D ↔ 0 ≤ z.re ∧ z.re < D ∧ 0 ≤ z.im ∧ z.im < D :=
  Iff.rfl

/-- Membership in a half-open box of `ℂ` given as a preimage of a product of intervals. -/
theorem dirichlet_mem_IcoBox {a b a' b' : ℝ} {w : ℂ} :
    w ∈ Complex.measurableEquivRealProd ⁻¹' (Set.Ico a b ×ˢ Set.Ico a' b') ↔
      (a ≤ w.re ∧ w.re < b) ∧ (a' ≤ w.im ∧ w.im < b') :=
  Iff.rfl

/-- A plaquette square as a preimage of a product of intervals. -/
theorem dirichlet_plaqSquare_eq (q r : ℤ) :
    plaqSquare q r = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (q : ℝ) ((q : ℝ) + 1) ×ˢ Set.Ico (r : ℝ) ((r : ℝ) + 1)) := by
  ext z
  rw [dirichlet_mem_plaqSquare, dirichlet_mem_IcoBox]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩

/-- The period box as a preimage of a product of intervals. -/
theorem dirichlet_periodBox_eq (D : ℝ) :
    periodBox D = Complex.measurableEquivRealProd ⁻¹' (Set.Ico 0 D ×ˢ Set.Ico 0 D) := by
  ext z
  rw [dirichlet_mem_periodBox, dirichlet_mem_IcoBox]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩

/-- Plaquette squares are measurable. -/
theorem dirichlet_measurableSet_plaqSquare (q r : ℤ) : MeasurableSet (plaqSquare q r) := by
  rw [dirichlet_plaqSquare_eq]
  first
    | exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
    | exact (MeasurableEquiv.measurableSet_preimage _).mpr
        (measurableSet_Ico.prod measurableSet_Ico)

/-- A plaquette square has Lebesgue measure `1`. -/
theorem dirichlet_volume_plaqSquare (q r : ℤ) : volume (plaqSquare q r) = 1 := by
  have hpre : volume (plaqSquare q r) = (volume : Measure (ℝ × ℝ))
      (Set.Ico (q : ℝ) ((q : ℝ) + 1) ×ˢ Set.Ico (r : ℝ) ((r : ℝ) + 1)) := by
    rw [dirichlet_plaqSquare_eq]
    exact Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
  have hprod : (volume : Measure (ℝ × ℝ))
      (Set.Ico (q : ℝ) ((q : ℝ) + 1) ×ˢ Set.Ico (r : ℝ) ((r : ℝ) + 1)) =
      volume (Set.Ico (q : ℝ) ((q : ℝ) + 1)) * volume (Set.Ico (r : ℝ) ((r : ℝ) + 1)) :=
    Measure.prod_prod _ _
  have e1 : (q : ℝ) + 1 - q = 1 := by ring
  have e2 : (r : ℝ) + 1 - r = 1 := by ring
  rw [hpre, hprod, Real.volume_Ico, Real.volume_Ico, e1, e2, ENNReal.ofReal_one, one_mul]

/-- A plaquette square has finite measure. -/
theorem dirichlet_volume_plaqSquare_ne_top (q r : ℤ) : volume (plaqSquare q r) ≠ ∞ := by
  rw [dirichlet_volume_plaqSquare]
  exact ENNReal.one_ne_top

/-- The box `[0, D)²` of `ℝ × ℝ` has finite measure. -/
theorem dirichlet_volume_Ico_prod_ne_top (D : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Set.Ico 0 D ×ˢ Set.Ico 0 D) ≠ ∞ := by
  have h : (volume : Measure (ℝ × ℝ)) (Set.Ico 0 D ×ˢ Set.Ico 0 D) =
      volume (Set.Ico (0 : ℝ) D) * volume (Set.Ico (0 : ℝ) D) := Measure.prod_prod _ _
  rw [h, Real.volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The period box has finite measure. -/
theorem dirichlet_volume_periodBox_ne_top (D : ℝ) : volume (periodBox D) ≠ ∞ := by
  have hpre : volume (periodBox D) =
      (volume : Measure (ℝ × ℝ)) (Set.Ico 0 D ×ˢ Set.Ico 0 D) := by
    rw [dirichlet_periodBox_eq]
    exact Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
  rw [hpre]
  exact dirichlet_volume_Ico_prod_ne_top D

/-- An integer is determined by any real number in `[m, m + 1)`. -/
theorem dirichlet_int_eq_of_mem {a b : ℤ} {x : ℝ} (ha : (a : ℝ) ≤ x) (ha' : x < a + 1)
    (hb : (b : ℝ) ≤ x) (hb' : x < b + 1) : a = b := by
  have h1 : (a : ℝ) < b + 1 := lt_of_le_of_lt ha hb'
  have h2 : (b : ℝ) < a + 1 := lt_of_le_of_lt hb ha'
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

/-- The squares of the plaquettes of `[0, d)²` tile the period box. -/
theorem dirichlet_iUnion_plaqSquare (d : ℕ) :
    (⋃ p ∈ Finset.range d ×ˢ Finset.range d, plaqSquare (p.1 : ℤ) (p.2 : ℤ)) =
      periodBox (d : ℝ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hp1' : p.1 < d := Finset.mem_range.mp hp1
    have hp2' : p.2 < d := Finset.mem_range.mp hp2
    have k1 : p.1 + 1 ≤ d := by omega
    have k2 : p.2 + 1 ≤ d := by omega
    have k1' : (p.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast k1
    have k2' : (p.2 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast k2
    have k3 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
    have k4 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    obtain ⟨a1, a2, a3, a4⟩ := dirichlet_mem_plaqSquare.mp hzp
    have e1 : ((p.1 : ℤ) : ℝ) = (p.1 : ℝ) := Int.cast_natCast _
    have e2 : ((p.2 : ℤ) : ℝ) = (p.2 : ℝ) := Int.cast_natCast _
    rw [e1] at a1 a2
    rw [e2] at a3 a4
    rw [dirichlet_mem_periodBox]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hz
    obtain ⟨a1, a2, a3, a4⟩ := dirichlet_mem_periodBox.mp hz
    refine Set.mem_iUnion₂.mpr ⟨(⌊z.re⌋₊, ⌊z.im⌋₊), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.floor_lt a1).mpr a2),
        Finset.mem_range.mpr ((Nat.floor_lt a3).mpr a4)⟩
    · show z ∈ plaqSquare ((⌊z.re⌋₊ : ℕ) : ℤ) ((⌊z.im⌋₊ : ℕ) : ℤ)
      have e1 : (((⌊z.re⌋₊ : ℕ) : ℤ) : ℝ) = ((⌊z.re⌋₊ : ℕ) : ℝ) := Int.cast_natCast _
      have e2 : (((⌊z.im⌋₊ : ℕ) : ℤ) : ℝ) = ((⌊z.im⌋₊ : ℕ) : ℝ) := Int.cast_natCast _
      rw [dirichlet_mem_plaqSquare, e1, e2]
      exact ⟨Nat.floor_le a1, Nat.lt_floor_add_one _, Nat.floor_le a3, Nat.lt_floor_add_one _⟩

/-- The sum over the plaquettes of `[0, d)²` of the integrals over their squares is the integral
over the period box. -/
theorem dirichlet_sum_setIntegral_plaqSquare (d : ℕ) {f : ℂ → ℝ}
    (hf : ∀ q r : ℤ, Integrable f (volume.restrict (plaqSquare q r))) :
    ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d, ∫ z in plaqSquare (q : ℤ) (r : ℤ), f z =
      ∫ z in periodBox (d : ℝ), f z := by
  have hdisj : Set.Pairwise (↑(Finset.range d ×ˢ Finset.range d) : Set (ℕ × ℕ))
      (Function.onFun Disjoint fun p : ℕ × ℕ => plaqSquare (p.1 : ℤ) (p.2 : ℤ)) := by
    intro p _ p' _ hne
    refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
    obtain ⟨a1, a2, a3, a4⟩ := dirichlet_mem_plaqSquare.mp hz
    obtain ⟨b1, b2, b3, b4⟩ := dirichlet_mem_plaqSquare.mp hz'
    have e1 : (p.1 : ℤ) = (p'.1 : ℤ) := dirichlet_int_eq_of_mem a1 a2 b1 b2
    have e2 : (p.2 : ℤ) = (p'.2 : ℤ) := dirichlet_int_eq_of_mem a3 a4 b3 b4
    have e1' : p.1 = p'.1 := by exact_mod_cast e1
    have e2' : p.2 = p'.2 := by exact_mod_cast e2
    exact Prod.ext e1' e2'
  have hint : ∀ p ∈ Finset.range d ×ˢ Finset.range d,
      IntegrableOn f (plaqSquare (p.1 : ℤ) (p.2 : ℤ)) := fun p _ => hf _ _
  have h2 : ∫ z in ⋃ p ∈ Finset.range d ×ˢ Finset.range d, plaqSquare (p.1 : ℤ) (p.2 : ℤ), f z =
      ∑ p ∈ Finset.range d ×ˢ Finset.range d, ∫ z in plaqSquare (p.1 : ℤ) (p.2 : ℤ), f z :=
    integral_biUnion_finset (s := fun p : ℕ × ℕ => plaqSquare (p.1 : ℤ) (p.2 : ℤ))
      (Finset.range d ×ˢ Finset.range d)
      (fun p _ => dirichlet_measurableSet_plaqSquare (p.1 : ℤ) (p.2 : ℤ)) hdisj hint
  have h1 : ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d, ∫ z in plaqSquare (q : ℤ) (r : ℤ), f z =
      ∑ p ∈ Finset.range d ×ˢ Finset.range d, ∫ z in plaqSquare (p.1 : ℤ) (p.2 : ℤ), f z :=
    (Finset.sum_product (Finset.range d) (Finset.range d)
      (fun p : ℕ × ℕ => ∫ z in plaqSquare (p.1 : ℤ) (p.2 : ℤ), f z)).symm
  rw [h1, ← h2, dirichlet_iUnion_plaqSquare d]

/-! ### Translation invariance of period-box integrals -/

/-- The integral over the period box as an iterated integral over `[0, D)²`. -/
theorem dirichlet_integral_periodBox_eq_iter {D : ℝ} {f : ℂ → ℝ} (hfm : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) :
    ∫ z in periodBox D, f z = ∫ x in Set.Ico 0 D, ∫ y in Set.Ico 0 D, f ⟨x, y⟩ := by
  have hm : Measurable (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) :=
    hfm.comp Complex.measurableEquivRealProd.symm.measurable
  have hint : IntegrableOn (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) (Set.Ico 0 D ×ˢ Set.Ico 0 D)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    dirichlet_integrable_of_bound hm (fun p => hC _) (dirichlet_volume_Ico_prod_ne_top D)
  have hset : Complex.measurableEquivRealProd.symm ⁻¹' periodBox D =
      Set.Ico 0 D ×ˢ Set.Ico 0 D := by
    ext p
    first
      | (show (0 ≤ p.1 ∧ p.1 < D ∧ 0 ≤ p.2 ∧ p.2 < D) ↔
            ((0 ≤ p.1 ∧ p.1 < D) ∧ (0 ≤ p.2 ∧ p.2 < D))
         exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩,
           fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩)
      | (simp only [Set.mem_preimage, Complex.measurableEquivRealProd_symm_apply,
           dirichlet_mem_periodBox, Set.mem_prod, Set.mem_Ico]
         tauto)
  have h1 : ∫ z in periodBox D, f z =
      ∫ p in Set.Ico 0 D ×ˢ Set.Ico 0 D, f ⟨p.1, p.2⟩ ∂((volume : Measure ℝ).prod volume) := by
    first
      | (rw [dirichlet_periodBox_eq]
         exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
           Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) _)
      | (rw [← hset]
         exact (Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
           Complex.measurableEquivRealProd.symm.measurableEmbedding f (periodBox D)).symm)
  rw [h1]
  exact setIntegral_prod (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) hint

/-- A set integral over `[0, D)` as an interval integral. -/
theorem dirichlet_setIntegral_Ico_eq_interval (g : ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∫ x in Set.Ico 0 D, g x = ∫ x in (0 : ℝ)..D, g x := by
  rw [intervalIntegral.integral_of_le hD, integral_Ico_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]

/-- The integral over `[0, D)` of a `D`-periodic function is translation invariant. -/
theorem dirichlet_setIntegral_Ico_add {g : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hg : Function.Periodic g D) (c : ℝ) :
    ∫ x in Set.Ico 0 D, g (x + c) = ∫ x in Set.Ico 0 D, g x := by
  rw [dirichlet_setIntegral_Ico_eq_interval _ hD, dirichlet_setIntegral_Ico_eq_interval _ hD,
    intervalIntegral.integral_comp_add_right g c, zero_add]
  have h := hg.intervalIntegral_add_eq c 0
  rw [zero_add, add_comm c D] at h
  exact h

/-- **Translation invariance on the period box.** For a bounded measurable `latticePt`-periodic
`f`, `∫_{periodBox} f (z + v) = ∫_{periodBox} f z`. -/
theorem dirichlet_integral_periodBox_add {D : ℝ} (hD : 0 ≤ D) {f : ℂ → ℝ} (hfm : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (hper : ∀ z (m₁ m₂ : ℤ), f (z + latticePt D m₁ m₂) = f z)
    (v : ℂ) : ∫ z in periodBox D, f (z + v) = ∫ z in periodBox D, f z := by
  have hfvm : Measurable (fun z => f (z + v)) := hfm.comp (measurable_add_const v)
  rw [dirichlet_integral_periodBox_eq_iter hfvm (fun z => hC (z + v)),
    dirichlet_integral_periodBox_eq_iter hfm hC]
  have hpt : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) + v = ⟨x + v.re, y + v.im⟩ := fun x y =>
    Complex.ext (by simp) (by simp)
  have hy : ∀ x : ℝ, Function.Periodic (fun y : ℝ => f ⟨x, y⟩) D := by
    intro x y
    have e : (⟨x, y + D⟩ : ℂ) = (⟨x, y⟩ : ℂ) + latticePt D 0 1 := by
      apply Complex.ext
      · first
          | simp [latticePt]
          | (show x = x + D * ((0 : ℤ) : ℝ); norm_num)
      · first
          | simp [latticePt]
          | (show y + D = y + D * ((1 : ℤ) : ℝ); norm_num)
    show f ⟨x, y + D⟩ = f ⟨x, y⟩
    rw [e, hper]
  have hx : Function.Periodic (fun x : ℝ => ∫ y in Set.Ico 0 D, f ⟨x, y⟩) D := by
    intro x
    show ∫ y in Set.Ico 0 D, f ⟨x + D, y⟩ = ∫ y in Set.Ico 0 D, f ⟨x, y⟩
    refine setIntegral_congr_fun measurableSet_Ico fun y _ => ?_
    have e : (⟨x + D, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) + latticePt D 1 0 := by
      apply Complex.ext
      · first
          | simp [latticePt]
          | (show x + D = x + D * ((1 : ℤ) : ℝ); norm_num)
      · first
          | simp [latticePt]
          | (show y = y + D * ((0 : ℤ) : ℝ); norm_num)
    show f ⟨x + D, y⟩ = f ⟨x, y⟩
    rw [e, hper]
  calc ∫ x in Set.Ico 0 D, ∫ y in Set.Ico 0 D, f ((⟨x, y⟩ : ℂ) + v)
      = ∫ x in Set.Ico 0 D, ∫ y in Set.Ico 0 D, f ⟨x + v.re, y⟩ := by
        refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
        calc ∫ y in Set.Ico 0 D, f ((⟨x, y⟩ : ℂ) + v)
            = ∫ y in Set.Ico 0 D, f ⟨x + v.re, y + v.im⟩ :=
              setIntegral_congr_fun measurableSet_Ico fun y _ => by rw [hpt]
          _ = ∫ y in Set.Ico 0 D, f ⟨x + v.re, y⟩ :=
              dirichlet_setIntegral_Ico_add hD (hy (x + v.re)) v.im
    _ = ∫ x in Set.Ico 0 D, ∫ y in Set.Ico 0 D, f ⟨x, y⟩ :=
        dirichlet_setIntegral_Ico_add hD hx v.re

/-! ### Unit directions and shifted squares -/

/-- `unitDir 0 = 1`. -/
theorem dirichlet_unitDir_zero : unitDir 0 = 1 := by
  first
    | rfl
    | simp [unitDir]

/-- `unitDir 1 = i`. -/
theorem dirichlet_unitDir_one : unitDir 1 = Complex.I := by
  first
    | rfl
    | simp [unitDir]

/-- Translating by `−i` maps `square (q, r)` onto `square (q, r − 1)`. -/
theorem dirichlet_preimage_sub_I (q r : ℤ) :
    (fun z : ℂ => z + -unitDir 1) ⁻¹' plaqSquare q (r - 1) = plaqSquare q r := by
  ext z
  have h1 : (z + -unitDir 1).re = z.re := by
    rw [dirichlet_unitDir_one, Complex.add_re, Complex.neg_re, Complex.I_re]; ring
  have h2 : (z + -unitDir 1).im = z.im - 1 := by
    rw [dirichlet_unitDir_one, Complex.add_im, Complex.neg_im, Complex.I_im]; ring
  have h3 : ((r - 1 : ℤ) : ℝ) = (r : ℝ) - 1 := by rw [Int.cast_sub, Int.cast_one]
  show z + -unitDir 1 ∈ plaqSquare q (r - 1) ↔ z ∈ plaqSquare q r
  rw [dirichlet_mem_plaqSquare, dirichlet_mem_plaqSquare, h1, h2, h3]
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, by linarith, by linarith⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, by linarith, by linarith⟩

/-- Translating by `−1` maps `square (q, r)` onto `square (q − 1, r)`. -/
theorem dirichlet_preimage_sub_one (q r : ℤ) :
    (fun z : ℂ => z + -unitDir 0) ⁻¹' plaqSquare (q - 1) r = plaqSquare q r := by
  ext z
  have h1 : (z + -unitDir 0).re = z.re - 1 := by
    rw [dirichlet_unitDir_zero, Complex.add_re, Complex.neg_re, Complex.one_re]; ring
  have h2 : (z + -unitDir 0).im = z.im := by
    rw [dirichlet_unitDir_zero, Complex.add_im, Complex.neg_im, Complex.one_im]; ring
  have h3 : ((q - 1 : ℤ) : ℝ) = (q : ℝ) - 1 := by rw [Int.cast_sub, Int.cast_one]
  show z + -unitDir 0 ∈ plaqSquare (q - 1) r ↔ z ∈ plaqSquare q r
  rw [dirichlet_mem_plaqSquare, dirichlet_mem_plaqSquare, h1, h2, h3]
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨by linarith, by linarith, a3, a4⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨by linarith, by linarith, a3, a4⟩

/-! ### Radii of the epochs -/

/-- The inner radius of a swept annulus is positive. -/
theorem dirichlet_inner_pos {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    {k : ℕ} (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) : 0 < E.ρ k S * E.t k :=
  mul_pos (E.ρ_pos k hk S hS) (lt_of_lt_of_le one_pos (E.one_le_t hk.le))

/-- The inner radius is at most the outer radius. -/
theorem dirichlet_inner_le_outer {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochs d R T B) {k : ℕ} (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) :
    E.ρ k S * E.t k ≤ E.ρ k S * E.t (k + 1) :=
  mul_le_mul_of_nonneg_left (E.t_mono k hk) (E.ρ_pos k hk S hS).le

/-- Four times the outer radius is at most `d`. -/
theorem dirichlet_four_outer_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (hR4 : 4 * R < (d : ℝ))
    (E : GrowthEpochs d R T B) {k : ℕ} (hk : k < E.K) {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) :
    4 * (E.ρ k S * E.t (k + 1)) ≤ (d : ℝ) := by
  have h : E.ρ k S * E.t (k + 1) ≤ R := E.rad k hk S hS
  linarith

/-! ### The gradient and the energy density of the test function -/

/-- The `j`-th partial derivative of the growth test function (defined off the circles). -/
def dirichletGrad {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (ζ : ℤ × ℤ → ℂ) (j : Fin 2) (w : ℂ) : ℝ :=
  ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k,
    blockCharge d ζ S * radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j w

/-- The `j`-th Dirichlet energy density `∑_{k,S} Q_S² (∂_j radLog_{k,S})²`. -/
def dirichletDensity {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (ζ : ℤ × ℤ → ℂ) (j : Fin 2) (w : ℂ) : ℝ :=
  ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k,
    blockCharge d ζ S ^ 2 *
      radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j w ^ 2

/-- `z ↦ φ z − φ (z + v)` is continuous for continuous `φ`. -/
theorem dirichlet_continuous_sub_shift {φ : ℂ → ℝ} (hφ : Continuous φ) (v : ℂ) :
    Continuous (fun z => φ z - φ (z + v)) := by
  have h2 : Continuous (fun z => φ (z + v)) := by
    first
      | exact hφ.comp (continuous_add_const v)
      | exact hφ.comp (continuous_id.add continuous_const)
      | fun_prop
  first
    | exact hφ.fun_sub h2
    | exact hφ.sub h2
    | fun_prop

/-- The growth test function is continuous. -/
theorem dirichlet_continuous_growthPsi {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)}
    {ζ : ℤ × ℤ → ℂ} (hd : 0 < d) (E : GrowthEpochs d R T B) : Continuous (growthPsi E ζ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h : growthPsi E ζ = fun z => ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k,
      blockCharge d ζ S * radLog d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) z := rfl
  rw [h]
  exact continuous_finsetSum _ fun k hk => continuous_finsetSum _ fun S hS =>
    continuous_const.mul
      (continuous_radLog hd' (dirichlet_inner_pos E (Finset.mem_range.mp hk) hS) _)

/-- The growth test function is bounded. -/
theorem dirichlet_abs_growthPsi_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (E : GrowthEpochs d R T B) : ∃ M : ℝ, ∀ z, |growthPsi E ζ z| ≤ M := by
  refine ⟨∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k,
    |blockCharge d ζ S| * Real.log (E.ρ k S * E.t (k + 1) / (E.ρ k S * E.t k)), fun z => ?_⟩
  unfold growthPsi
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  have ha := dirichlet_inner_pos E (Finset.mem_range.mp hk) hS
  have hab := dirichlet_inner_le_outer E (Finset.mem_range.mp hk) hS
  rw [abs_mul, abs_of_nonneg (radLog_nonneg ha hab _ _)]
  exact mul_le_mul_of_nonneg_left (radLog_le ha hab _ _) (abs_nonneg _)

/-- The gradient is measurable. -/
theorem dirichlet_measurable_grad {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (E : GrowthEpochs d R T B) (j : Fin 2) : Measurable (dirichletGrad E ζ j) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  show Measurable (fun w => ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k,
    blockCharge d ζ S * radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j w)
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun S _ =>
    (measurable_radLogGrad hd' _ _ _ j).const_mul _

/-- The gradient is bounded. -/
theorem dirichlet_abs_grad_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (E : GrowthEpochs d R T B) (j : Fin 2) : ∃ C : ℝ, ∀ w, |dirichletGrad E ζ j w| ≤ C := by
  refine ⟨∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k, |blockCharge d ζ S| * (1 / (E.ρ k S * E.t k)),
    fun w => ?_⟩
  unfold dirichletGrad
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_radLogGrad_le (dirichlet_inner_pos E (Finset.mem_range.mp hk) hS) _ j w) (abs_nonneg _)

/-- The energy density is measurable. -/
theorem dirichlet_measurable_density {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (E : GrowthEpochs d R T B) (j : Fin 2) :
    Measurable (dirichletDensity E ζ j) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  show Measurable (fun w => ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k,
    blockCharge d ζ S ^ 2 *
      radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j w ^ 2)
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun S _ =>
    ((measurable_radLogGrad hd' _ _ _ j).pow_const 2).const_mul _

/-- The energy density is bounded. -/
theorem dirichlet_abs_density_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (E : GrowthEpochs d R T B) (j : Fin 2) : ∃ C : ℝ, ∀ w, |dirichletDensity E ζ j w| ≤ C := by
  refine ⟨∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k,
    blockCharge d ζ S ^ 2 * (1 / (E.ρ k S * E.t k)) ^ 2, fun w => ?_⟩
  unfold dirichletDensity
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (dirichlet_sq_le_of_abs_le
    (abs_radLogGrad_le (dirichlet_inner_pos E (Finset.mem_range.mp hk) hS) _ j w)) (sq_nonneg _)

/-- The energy density is `latticePt`-periodic. -/
theorem dirichlet_density_add_latticePt {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)}
    {ζ : ℤ × ℤ → ℂ} (hd : 0 < d) (E : GrowthEpochs d R T B) (j : Fin 2) (z : ℂ) (m₁ m₂ : ℤ) :
    dirichletDensity E ζ j (z + latticePt d m₁ m₂) = dirichletDensity E ζ j z := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold dirichletDensity
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => ?_
  rw [radLogGrad_add_latticePt hd']

/-- A nonzero value of `radLogGrad` certifies membership in the open annulus. -/
theorem dirichlet_mem_annulus_of_ne {D a b : ℝ} {c : ℂ} {j : Fin 2} {z : ℂ}
    (h : radLogGrad D a b c j z ≠ 0) : a < torusDist D z c ∧ torusDist D z c < b := by
  by_contra hc
  apply h
  unfold radLogGrad
  exact if_neg hc

/-- **Disjoint annuli.** Pointwise, the square of the gradient is the energy density: at most one
term of the double sum is nonzero. -/
theorem dirichlet_grad_sq_eq {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (E : GrowthEpochs d R T B) (j : Fin 2) (w : ℂ) :
    dirichletGrad E ζ j w ^ 2 = dirichletDensity E ζ j w := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : ∀ k ∈ Finset.range E.K, ∀ S ∈ E.P k, ∀ k' ∈ Finset.range E.K, ∀ S' ∈ E.P k',
      (k ≠ k' ∨ S ≠ S') →
      blockCharge d ζ S *
        radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j w ≠ 0 →
      blockCharge d ζ S' *
        radLogGrad d (E.ρ k' S' * E.t k') (E.ρ k' S' * E.t (k' + 1)) (E.c k' S') j w ≠ 0 →
      False := by
    intro k hk S hS k' hk' S' hS' hne hxk hxk'
    obtain ⟨h1, h2⟩ := dirichlet_mem_annulus_of_ne (right_ne_zero_of_mul hxk)
    obtain ⟨h1', h2'⟩ := dirichlet_mem_annulus_of_ne (right_ne_zero_of_mul hxk')
    exact E.annuli_disjoint hd' (Finset.mem_range.mp hk) (Finset.mem_range.mp hk') hS hS' hne w
      h1 h2 h1' h2'
  have key : (∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k, blockCharge d ζ S *
      radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j w) ^ 2 =
      ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k, (blockCharge d ζ S *
        radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j w) ^ 2 :=
    dirichlet_sq_double_sum _ _ _ hx
  unfold dirichletGrad dirichletDensity
  rw [key]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => ?_
  ring

/-! ### FTC on unit segments and the pointwise bound -/

/-- `ψ (w + u_j) − ψ w = ∫_{(0,1]} G_j (w + s u_j) ds` (FTC on each radial logarithm). -/
theorem dirichlet_psi_diff_eq {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) (j : Fin 2) (w : ℂ) :
    growthPsi E ζ (w + unitDir j) - growthPsi E ζ w =
      ∫ s in Set.Ioc (0 : ℝ) 1, dirichletGrad E ζ j (w + (s : ℂ) * unitDir j) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hIoc : volume (Set.Ioc (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hcont : Continuous (fun s : ℝ => w + (s : ℂ) * unitDir j) := by
    first
      | exact continuous_const.fun_add (Complex.continuous_ofReal.fun_mul continuous_const)
      | exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      | fun_prop
  have hterm : ∀ k ∈ Finset.range E.K, ∀ S ∈ E.P k, Integrable (fun s : ℝ => blockCharge d ζ S *
      radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j
        (w + (s : ℂ) * unitDir j))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k hk S hS
    have ha := dirichlet_inner_pos E (Finset.mem_range.mp hk) hS
    have hm : Measurable (fun s : ℝ =>
        radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j
          (w + (s : ℂ) * unitDir j)) :=
      (measurable_radLogGrad hd' _ _ _ j).comp hcont.measurable
    exact (dirichlet_integrable_of_bound hm (fun s => abs_radLogGrad_le ha _ j _) hIoc).const_mul _
  have hsum : ∀ k ∈ Finset.range E.K, Integrable (fun s : ℝ => ∑ S ∈ E.P k, blockCharge d ζ S *
      radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j
        (w + (s : ℂ) * unitDir j))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun k hk => integrable_finsetSum _ (hterm k hk)
  unfold dirichletGrad growthPsi
  rw [integral_finsetSum _ hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ (hterm k hk), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have ha := dirichlet_inner_pos E (Finset.mem_range.mp hk) hS
  have hab := dirichlet_inner_le_outer E (Finset.mem_range.mp hk) hS
  have hb := dirichlet_four_outer_le hR4 E (Finset.mem_range.mp hk) hS
  rw [integral_const_mul, ← mul_sub, radLog_add_unitDir_sub hd' ha hab hb,
    intervalIntegral.integral_of_le zero_le_one]

/-- Pointwise: `(ψ (w + u_j) − ψ w)² ≤ ∫_{(0,1]} H_j (w + s u_j) ds`. -/
theorem dirichlet_sq_psi_diff_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) (j : Fin 2) (w : ℂ) :
    (growthPsi E ζ (w + unitDir j) - growthPsi E ζ w) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1, dirichletDensity E ζ j (w + (s : ℂ) * unitDir j) := by
  have hIoc : volume (Set.Ioc (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hvol : (volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  obtain ⟨CG, hCG⟩ := dirichlet_abs_grad_le (ζ := ζ) E j
  have hcont : Continuous (fun s : ℝ => w + (s : ℂ) * unitDir j) := by
    first
      | exact continuous_const.fun_add (Complex.continuous_ofReal.fun_mul continuous_const)
      | exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      | fun_prop
  have hGm : Measurable (fun s : ℝ => dirichletGrad E ζ j (w + (s : ℂ) * unitDir j)) :=
    (dirichlet_measurable_grad hd E j).comp hcont.measurable
  have hG : Integrable (fun s : ℝ => dirichletGrad E ζ j (w + (s : ℂ) * unitDir j))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    dirichlet_integrable_of_bound hGm (fun s => hCG _) hIoc
  have hG2 : Integrable (fun s : ℝ => dirichletGrad E ζ j (w + (s : ℂ) * unitDir j) ^ 2)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    dirichlet_integrable_of_bound (hGm.pow_const 2) (fun s => dirichlet_abs_sq_le (hCG _)) hIoc
  rw [dirichlet_psi_diff_eq hd hR4 E j w]
  calc (∫ s in Set.Ioc (0 : ℝ) 1, dirichletGrad E ζ j (w + (s : ℂ) * unitDir j)) ^ 2
      ≤ ∫ s in Set.Ioc (0 : ℝ) 1, dirichletGrad E ζ j (w + (s : ℂ) * unitDir j) ^ 2 :=
        dirichlet_sq_integral_le hvol hG hG2
    _ = ∫ s in Set.Ioc (0 : ℝ) 1, dirichletDensity E ζ j (w + (s : ℂ) * unitDir j) :=
        integral_congr_ae (Filter.Eventually.of_forall fun s => dirichlet_grad_sq_eq hd E j _)

/-! ### Integration over the period box -/

/-- `∫_{periodBox} (ψ z − ψ (z − u_j))² ≤ ∫_{periodBox} H_j` (pointwise bound, Fubini over
`(0, 1]`, periodicity of `H_j`). -/
theorem dirichlet_integral_sq_diff_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) (j : Fin 2) :
    ∫ z in periodBox (d : ℝ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2 ≤
      ∫ z in periodBox (d : ℝ), dirichletDensity E ζ j z := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨M, hM⟩ := dirichlet_abs_growthPsi_le (ζ := ζ) E
  obtain ⟨CH, hCH⟩ := dirichlet_abs_density_le (ζ := ζ) E j
  have hbox : volume (periodBox (d : ℝ)) ≠ ∞ := dirichlet_volume_periodBox_ne_top _
  have hIoc : volume (Set.Ioc (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hψc : Continuous (growthPsi E ζ) := dirichlet_continuous_growthPsi hd E
  have hF1 : Continuous (fun z => growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) :=
    dirichlet_continuous_sub_shift hψc (-unitDir j)
  have hFc : Continuous (fun z => (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2) := by
    first
      | exact hF1.fun_pow 2
      | exact hF1.pow 2
      | fun_prop
  have hFb : ∀ z, |(growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2| ≤ (2 * M) ^ 2 := by
    intro z
    have h1 := hM z
    have h2 := hM (z + -unitDir j)
    have h3 : |growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)| ≤ 2 * M := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact dirichlet_abs_sq_le h3
  have hFint : Integrable (fun z => (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2)
      (volume.restrict (periodBox (d : ℝ))) :=
    dirichlet_integrable_of_bound hFc.measurable hFb hbox
  have hHm : Measurable (dirichletDensity E ζ j) := dirichlet_measurable_density hd E j
  have hcont : Continuous (fun p : ℂ × ℝ => p.1 + -unitDir j + (p.2 : ℂ) * unitDir j) := by
    first
      | exact (continuous_fst.fun_add continuous_const).fun_add
          ((Complex.continuous_ofReal.comp continuous_snd).fun_mul continuous_const)
      | exact (continuous_fst.add continuous_const).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      | fun_prop
  have hPm : Measurable (Function.uncurry fun (z : ℂ) (s : ℝ) =>
      dirichletDensity E ζ j (z + -unitDir j + (s : ℂ) * unitDir j)) :=
    hHm.comp hcont.measurable
  haveI : IsFiniteMeasure (volume.restrict (periodBox (d : ℝ))) :=
    isFiniteMeasure_restrict.mpr hbox
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr hIoc
  have hPint : Integrable (Function.uncurry fun (z : ℂ) (s : ℝ) =>
      dirichletDensity E ζ j (z + -unitDir j + (s : ℂ) * unitDir j))
      ((volume.restrict (periodBox (d : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    Integrable.of_bound hPm.aestronglyMeasurable CH
      (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans
        (hCH (p.1 + -unitDir j + (p.2 : ℂ) * unitDir j)))
  have hpt : ∀ z, (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1, dirichletDensity E ζ j (z + -unitDir j + (s : ℂ) * unitDir j) := by
    intro z
    have h := dirichlet_sq_psi_diff_le (ζ := ζ) hd hR4 E j (z + -unitDir j)
    rwa [neg_add_cancel_right] at h
  have hshift : ∀ s : ℝ, ∫ z in periodBox (d : ℝ),
      dirichletDensity E ζ j (z + -unitDir j + (s : ℂ) * unitDir j) =
        ∫ z in periodBox (d : ℝ), dirichletDensity E ζ j z := by
    intro s
    have h := dirichlet_integral_periodBox_add hd'.le hHm hCH
      (dirichlet_density_add_latticePt (ζ := ζ) hd E j) (-unitDir j + (s : ℂ) * unitDir j)
    simp only [← add_assoc] at h
    exact h
  calc ∫ z in periodBox (d : ℝ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2
      ≤ ∫ z in periodBox (d : ℝ), ∫ s in Set.Ioc (0 : ℝ) 1,
          dirichletDensity E ζ j (z + -unitDir j + (s : ℂ) * unitDir j) :=
        integral_mono hFint hPint.integral_prod_left hpt
    _ = ∫ s in Set.Ioc (0 : ℝ) 1, ∫ z in periodBox (d : ℝ),
          dirichletDensity E ζ j (z + -unitDir j + (s : ℂ) * unitDir j) :=
        integral_integral_swap hPint
    _ = ∫ s in Set.Ioc (0 : ℝ) 1, ∫ z in periodBox (d : ℝ), dirichletDensity E ζ j z :=
        integral_congr_ae (Filter.Eventually.of_forall hshift)
    _ = ∫ z in periodBox (d : ℝ), dirichletDensity E ζ j z := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]

/-- One direction: `∑_{q,r} (∫_{square (q,r)} (ψ z − ψ (z − u_j)))² ≤ ∫_{periodBox} H_j`. -/
theorem dirichlet_sum_sq_le_density {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) (j : Fin 2) :
    ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      (∫ z in plaqSquare (q : ℤ) (r : ℤ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j))) ^ 2
      ≤ ∫ z in periodBox (d : ℝ), dirichletDensity E ζ j z := by
  obtain ⟨M, hM⟩ := dirichlet_abs_growthPsi_le (ζ := ζ) E
  have hψc : Continuous (growthPsi E ζ) := dirichlet_continuous_growthPsi hd E
  have hFc : Continuous (fun z => growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) :=
    dirichlet_continuous_sub_shift hψc (-unitDir j)
  have hFb : ∀ z, |growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)| ≤ 2 * M := by
    intro z
    have h1 := hM z
    have h2 := hM (z + -unitDir j)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hF2c : Continuous (fun z => (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2) := by
    first
      | exact hFc.fun_pow 2
      | exact hFc.pow 2
      | fun_prop
  have hF2m : Measurable (fun z => (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2) :=
    hF2c.measurable
  have hF2b : ∀ z, |(growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2| ≤ (2 * M) ^ 2 :=
    fun z => dirichlet_abs_sq_le (hFb z)
  have step1 : ∀ q r : ℤ,
      (∫ z in plaqSquare q r, (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j))) ^ 2 ≤
        ∫ z in plaqSquare q r, (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2 := by
    intro q r
    have hν : (volume.restrict (plaqSquare q r)) Set.univ = 1 := by
      rw [Measure.restrict_apply_univ, dirichlet_volume_plaqSquare]
    exact dirichlet_sq_integral_le hν
      (dirichlet_integrable_of_bound hFc.measurable hFb (dirichlet_volume_plaqSquare_ne_top q r))
      (dirichlet_integrable_of_bound hF2m hF2b (dirichlet_volume_plaqSquare_ne_top q r))
  have step2 : ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      ∫ z in plaqSquare (q : ℤ) (r : ℤ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2 =
        ∫ z in periodBox (d : ℝ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2 :=
    dirichlet_sum_setIntegral_plaqSquare d fun q r =>
      dirichlet_integrable_of_bound hF2m hF2b (dirichlet_volume_plaqSquare_ne_top q r)
  have step3 := dirichlet_integral_sq_diff_le (ζ := ζ) hd hR4 E j
  calc ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
        (∫ z in plaqSquare (q : ℤ) (r : ℤ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j))) ^ 2
      ≤ ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
        ∫ z in plaqSquare (q : ℤ) (r : ℤ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2 :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => step1 (q : ℤ) (r : ℤ)
    _ = ∫ z in periodBox (d : ℝ), (growthPsi E ζ z - growthPsi E ζ (z + -unitDir j)) ^ 2 := step2
    _ ≤ ∫ z in periodBox (d : ℝ), dirichletDensity E ζ j z := step3

/-! ### Plaquette averages and the two families of edge differences -/

/-- `Ψ(q, r) − Ψ(q, r − 1) = ∫_{square (q, r)} (ψ z − ψ (z − i))`. -/
theorem dirichlet_plaqAvg_sub_r {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (E : GrowthEpochs d R T B) (q r : ℤ) :
    plaqAvg (growthPsi E ζ) q r - plaqAvg (growthPsi E ζ) q (r - 1) =
      ∫ z in plaqSquare q r, (growthPsi E ζ z - growthPsi E ζ (z + -unitDir 1)) := by
  obtain ⟨M, hM⟩ := dirichlet_abs_growthPsi_le (ζ := ζ) E
  have hψc : Continuous (growthPsi E ζ) := dirichlet_continuous_growthPsi hd E
  have hvol := dirichlet_volume_plaqSquare_ne_top q r
  have h1 : Integrable (growthPsi E ζ) (volume.restrict (plaqSquare q r)) :=
    dirichlet_integrable_of_bound hψc.measurable hM hvol
  have h2 : Integrable (fun z => growthPsi E ζ (z + -unitDir 1))
      (volume.restrict (plaqSquare q r)) :=
    dirichlet_integrable_of_bound (hψc.measurable.comp (measurable_add_const _))
      (fun z => hM _) hvol
  have htr : ∫ z in plaqSquare q r, growthPsi E ζ (z + -unitDir 1) =
      ∫ z in plaqSquare q (r - 1), growthPsi E ζ z := by
    rw [← dirichlet_preimage_sub_I q r]
    exact dirichlet_setIntegral_comp_add (growthPsi E ζ) (-unitDir 1) (plaqSquare q (r - 1))
  show (∫ z in plaqSquare q r, growthPsi E ζ z) - (∫ z in plaqSquare q (r - 1), growthPsi E ζ z) = _
  rw [integral_sub h1 h2, htr]

/-- `Ψ(q, r) − Ψ(q − 1, r) = ∫_{square (q, r)} (ψ z − ψ (z − 1))`. -/
theorem dirichlet_plaqAvg_sub_q {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (E : GrowthEpochs d R T B) (q r : ℤ) :
    plaqAvg (growthPsi E ζ) q r - plaqAvg (growthPsi E ζ) (q - 1) r =
      ∫ z in plaqSquare q r, (growthPsi E ζ z - growthPsi E ζ (z + -unitDir 0)) := by
  obtain ⟨M, hM⟩ := dirichlet_abs_growthPsi_le (ζ := ζ) E
  have hψc : Continuous (growthPsi E ζ) := dirichlet_continuous_growthPsi hd E
  have hvol := dirichlet_volume_plaqSquare_ne_top q r
  have h1 : Integrable (growthPsi E ζ) (volume.restrict (plaqSquare q r)) :=
    dirichlet_integrable_of_bound hψc.measurable hM hvol
  have h2 : Integrable (fun z => growthPsi E ζ (z + -unitDir 0))
      (volume.restrict (plaqSquare q r)) :=
    dirichlet_integrable_of_bound (hψc.measurable.comp (measurable_add_const _))
      (fun z => hM _) hvol
  have htr : ∫ z in plaqSquare q r, growthPsi E ζ (z + -unitDir 0) =
      ∫ z in plaqSquare (q - 1) r, growthPsi E ζ z := by
    rw [← dirichlet_preimage_sub_one q r]
    exact dirichlet_setIntegral_comp_add (growthPsi E ζ) (-unitDir 0) (plaqSquare (q - 1) r)
  show (∫ z in plaqSquare q r, growthPsi E ζ z) - (∫ z in plaqSquare (q - 1) r, growthPsi E ζ z) = _
  rw [integral_sub h1 h2, htr]

/-- The `X^q` family: `∑_{q,r} (Ψ(q, r) − Ψ(q, r − 1))² ≤ ∫_{periodBox} H_1`. -/
theorem dirichlet_sum_sq_r_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) :
    ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      (plaqAvg (growthPsi E ζ) (q : ℤ) (r : ℤ) - plaqAvg (growthPsi E ζ) (q : ℤ) ((r : ℤ) - 1)) ^ 2
      ≤ ∫ z in periodBox (d : ℝ), dirichletDensity E ζ 1 z := by
  calc ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
        (plaqAvg (growthPsi E ζ) (q : ℤ) (r : ℤ) -
          plaqAvg (growthPsi E ζ) (q : ℤ) ((r : ℤ) - 1)) ^ 2
      = ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
        (∫ z in plaqSquare (q : ℤ) (r : ℤ),
          (growthPsi E ζ z - growthPsi E ζ (z + -unitDir 1))) ^ 2 :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
          rw [dirichlet_plaqAvg_sub_r hd E (q : ℤ) (r : ℤ)]
    _ ≤ ∫ z in periodBox (d : ℝ), dirichletDensity E ζ 1 z :=
        dirichlet_sum_sq_le_density hd hR4 E 1

/-- The `X^r` family: `∑_{q,r} (Ψ(q − 1, r) − Ψ(q, r))² ≤ ∫_{periodBox} H_0`. -/
theorem dirichlet_sum_sq_q_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) :
    ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      (plaqAvg (growthPsi E ζ) ((q : ℤ) - 1) (r : ℤ) - plaqAvg (growthPsi E ζ) (q : ℤ) (r : ℤ)) ^ 2
      ≤ ∫ z in periodBox (d : ℝ), dirichletDensity E ζ 0 z := by
  calc ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
        (plaqAvg (growthPsi E ζ) ((q : ℤ) - 1) (r : ℤ) -
          plaqAvg (growthPsi E ζ) (q : ℤ) (r : ℤ)) ^ 2
      = ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
        (∫ z in plaqSquare (q : ℤ) (r : ℤ),
          (growthPsi E ζ z - growthPsi E ζ (z + -unitDir 0))) ^ 2 :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
          rw [← dirichlet_plaqAvg_sub_q hd E (q : ℤ) (r : ℤ)]
          ring
    _ ≤ ∫ z in periodBox (d : ℝ), dirichletDensity E ζ 0 z :=
        dirichlet_sum_sq_le_density hd hR4 E 0

/-! ### The total energy -/

/-- `∫_{periodBox} (H_0 + H_1) = 2π L` (polar coordinates per annulus, M5). -/
theorem dirichlet_density_total {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ}
    (hd : 0 < d) (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) :
    (∫ z in periodBox (d : ℝ), dirichletDensity E ζ 0 z) +
      ∫ z in periodBox (d : ℝ), dirichletDensity E ζ 1 z = 2 * Real.pi * growthL E ζ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbox : volume (periodBox (d : ℝ)) ≠ ∞ := dirichlet_volume_periodBox_ne_top _
  have hH : ∀ j : Fin 2,
      Integrable (dirichletDensity E ζ j) (volume.restrict (periodBox (d : ℝ))) := by
    intro j
    obtain ⟨C, hC⟩ := dirichlet_abs_density_le (ζ := ζ) E j
    exact dirichlet_integrable_of_bound (dirichlet_measurable_density hd E j) hC hbox
  have hg : ∀ k ∈ Finset.range E.K, ∀ S ∈ E.P k, ∀ j : Fin 2, Integrable
      (fun z => radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) j z ^ 2)
      (volume.restrict (periodBox (d : ℝ))) := by
    intro k hk S hS j
    have ha := dirichlet_inner_pos E (Finset.mem_range.mp hk) hS
    exact dirichlet_integrable_of_bound ((measurable_radLogGrad hd' _ _ _ j).pow_const 2)
      (fun z => dirichlet_abs_sq_le (abs_radLogGrad_le ha _ j z)) hbox
  have hterm : ∀ k ∈ Finset.range E.K, ∀ S ∈ E.P k, Integrable
      (fun z => blockCharge d ζ S ^ 2 *
        (radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 0 z ^ 2 +
          radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 1 z ^ 2))
      (volume.restrict (periodBox (d : ℝ))) :=
    fun k hk S hS => ((hg k hk S hS 0).add (hg k hk S hS 1)).const_mul _
  have hsum : ∀ k ∈ Finset.range E.K, Integrable
      (fun z => ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 *
        (radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 0 z ^ 2 +
          radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 1 z ^ 2))
      (volume.restrict (periodBox (d : ℝ))) :=
    fun k hk => integrable_finsetSum _ (hterm k hk)
  have hpt : ∀ z, dirichletDensity E ζ 0 z + dirichletDensity E ζ 1 z =
      ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 *
        (radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 0 z ^ 2 +
          radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 1 z ^ 2) := by
    intro z
    unfold dirichletDensity
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  have hcongr : ∫ z in periodBox (d : ℝ), (dirichletDensity E ζ 0 z + dirichletDensity E ζ 1 z) =
      ∫ z in periodBox (d : ℝ), ∑ k ∈ Finset.range E.K, ∑ S ∈ E.P k, blockCharge d ζ S ^ 2 *
        (radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 0 z ^ 2 +
          radLogGrad d (E.ρ k S * E.t k) (E.ρ k S * E.t (k + 1)) (E.c k S) 1 z ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [← integral_add (hH 0) (hH 1), hcongr, integral_finsetSum _ hsum]
  unfold growthL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ (hterm k hk), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have ha := dirichlet_inner_pos E (Finset.mem_range.mp hk) hS
  have hab := dirichlet_inner_le_outer E (Finset.mem_range.mp hk) hS
  have hb := dirichlet_four_outer_le hR4 E (Finset.mem_range.mp hk) hS
  have hρ : E.ρ k S ≠ 0 := (E.ρ_pos k (Finset.mem_range.mp hk) S hS).ne'
  rw [integral_const_mul, integral_radLogGrad_sq hd' ha hab hb, mul_div_mul_left _ _ hρ]
  ring

/-! ### The main estimate -/

/-- `∑ X² ≤ ∫ |∇ψ|² = 2π L`. -/
theorem sum_sq_plaqAvg_diff_le {d : ℕ} {R T : ℝ} {B : Finset (ℕ × ℕ)} {ζ : ℤ × ℤ → ℂ} (hd : 0 < d)
    (hR4 : 4 * R < (d : ℝ)) (E : GrowthEpochs d R T B) :
    ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      ((plaqAvg (growthPsi E ζ) (q : ℤ) (r : ℤ) - plaqAvg (growthPsi E ζ) (q : ℤ) ((r : ℤ) - 1)) ^ 2 +
       (plaqAvg (growthPsi E ζ) ((q : ℤ) - 1) (r : ℤ) - plaqAvg (growthPsi E ζ) (q : ℤ) (r : ℤ)) ^ 2)
      ≤ 2 * Real.pi * growthL E ζ := by
  have h1 := dirichlet_sum_sq_r_le (ζ := ζ) hd hR4 E
  have h0 := dirichlet_sum_sq_q_le (ζ := ζ) hd hR4 E
  have htot := dirichlet_density_total (ζ := ζ) hd hR4 E
  simp only [Finset.sum_add_distrib]
  linarith

end BLT

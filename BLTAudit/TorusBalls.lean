module

public import BLTAudit.BallMerge

@[expose] public section

/-!
# M3. Distance and balls on the flat torus `ℂ / (dℤ + dℤ i)` (§4.3)

The ball growth of §4.3 takes place on the flat torus of side `d`. This file sets up the objects
used by the files of section M:

* `sper d x = x − d · round (x / d)`, the signed periodic difference, with `|sper d x| ≤ d / 2`
  (`abs_sper_le`), `|sper d x| ≤ |x − d m|` for every integer `m` (`abs_sper_le_abs_sub`),
  invariance under `x ↦ x + d m` (`sper_add_mul`) and `sper d x = x − d m` when `|x − d m| < d / 2`
  (`sper_eq_of_abs_lt`);
* `torusDist d z w`, the Euclidean distance on the torus: nonnegative, symmetric, zero on the
  diagonal, the triangle inequality (`torusDist_triangle`), `torusDist d z w ≤ ‖z − w − λ‖` for every
  lattice vector `λ = latticePt d m₁ m₂` with equality when the right side is `< d / 2`
  (`torusDist_le_norm`, `torusDist_eq_norm_of_lt`), and invariance under lattice translates
  (`torusDist_add_latticePt_left`);
* `nearLift d z w`, the translate of `w` nearest to `z` (`norm_sub_nearLift`,
  `nearLift_eq_add_latticePt`), and the merged centre `torusMerge` on the torus, whose ball of radius
  `r₁ + r₂` contains both merged balls in centre-distance form (`torusDist_torusMerge_left/right`,
  from `norm_mergeCenter_sub_left/right` of `BallMerge.lean`);
* plaquette centres `plaqCenter`, `plaqCenterZ`, plaquette squares `plaqSquare` and the period box
  `periodBox`: reducing the indices mod `d` moves a centre by a lattice vector (`plaqCenter_emod`),
  neighbouring centres are at torus distance `≤ 1`, and the points of a plaquette square are within
  torus distance `1` of its centre.

Not proved here: the ball growth itself (the epochs, their disjointness and radius bounds, M4), the
radial logarithms and their energies (M5), the test function and its averages (M6, M7), the
discrete duality (M8) or (L17); nothing toward [HA], [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-! ### Definitions -/

/-- Signed periodic difference `x − d · round (x / d)`, in `[−d/2, d/2]`. -/
def sper (d x : ℝ) : ℝ := x - d * round (x / d)

/-- Euclidean distance on the flat torus `ℂ / (dℤ + dℤ i)`. -/
def torusDist (d : ℝ) (z w : ℂ) : ℝ := Real.sqrt (sper d (z.re - w.re) ^ 2 + sper d (z.im - w.im) ^ 2)

/-- The lattice point `d m₁ + d m₂ i`. -/
def latticePt (d : ℝ) (m₁ m₂ : ℤ) : ℂ := ⟨d * m₁, d * m₂⟩

/-- The translate of `w` nearest to `z`. -/
def nearLift (d : ℝ) (z w : ℂ) : ℂ := z - ⟨sper d (z.re - w.re), sper d (z.im - w.im)⟩

/-- Merged centre on the torus: `mergeCenter` of `c₁` and the translate of `c₂` nearest to `c₁`. -/
def torusMerge (d : ℝ) (c₁ c₂ : ℂ) (r₁ r₂ : ℝ) : ℂ := mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂

/-- Centre of plaquette `p = (q, r)`. -/
def plaqCenter (p : ℕ × ℕ) : ℂ := ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩

/-- The half-open unit square of plaquette `(q, r)`. -/
def plaqSquare (q r : ℤ) : Set ℂ := {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re < q + 1 ∧ (r : ℝ) ≤ z.im ∧ z.im < r + 1}

/-- The half-open period box `[0, d)²`. -/
def periodBox (d : ℝ) : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re < d ∧ 0 ≤ z.im ∧ z.im < d}

/-! ### Coordinates of the defined points -/

/-- Real part of a lattice point. -/
theorem torus_latticePt_re (d : ℝ) (m₁ m₂ : ℤ) : (latticePt d m₁ m₂).re = d * m₁ := rfl

/-- Imaginary part of a lattice point. -/
theorem torus_latticePt_im (d : ℝ) (m₁ m₂ : ℤ) : (latticePt d m₁ m₂).im = d * m₂ := rfl

/-- Real part of the nearest translate. -/
theorem torus_nearLift_re (d : ℝ) (z w : ℂ) : (nearLift d z w).re = z.re - sper d (z.re - w.re) := by
  first
    | rfl
    | (unfold nearLift; rw [Complex.sub_re])

/-- Imaginary part of the nearest translate. -/
theorem torus_nearLift_im (d : ℝ) (z w : ℂ) : (nearLift d z w).im = z.im - sper d (z.im - w.im) := by
  first
    | rfl
    | (unfold nearLift; rw [Complex.sub_im])

/-- Real part of a plaquette centre. -/
theorem torus_plaqCenter_re (a b : ℕ) : (plaqCenter (a, b)).re = (a : ℝ) + 1 / 2 := rfl

/-- Imaginary part of a plaquette centre. -/
theorem torus_plaqCenter_im (a b : ℕ) : (plaqCenter (a, b)).im = (b : ℝ) + 1 / 2 := rfl

/-- Real part of a plaquette centre (pair form). -/
theorem torus_plaqCenter_re' (p : ℕ × ℕ) : (plaqCenter p).re = (p.1 : ℝ) + 1 / 2 := rfl

/-- Imaginary part of a plaquette centre (pair form). -/
theorem torus_plaqCenter_im' (p : ℕ × ℕ) : (plaqCenter p).im = (p.2 : ℝ) + 1 / 2 := rfl

/-- Real part of `z − w − λ`. -/
theorem torus_sub_latticePt_re (d : ℝ) (z w : ℂ) (m₁ m₂ : ℤ) :
    (z - w - latticePt d m₁ m₂).re = z.re - w.re - d * m₁ := by
  rw [Complex.sub_re, Complex.sub_re, torus_latticePt_re]

/-- Imaginary part of `z − w − λ`. -/
theorem torus_sub_latticePt_im (d : ℝ) (z w : ℂ) (m₁ m₂ : ℤ) :
    (z - w - latticePt d m₁ m₂).im = z.im - w.im - d * m₂ := by
  rw [Complex.sub_im, Complex.sub_im, torus_latticePt_im]

/-- Sum of two lattice points. -/
theorem torus_latticePt_add (d : ℝ) (m₁ m₂ n₁ n₂ : ℤ) :
    latticePt d m₁ m₂ + latticePt d n₁ n₂ = latticePt d (m₁ + n₁) (m₂ + n₂) := by
  apply Complex.ext
  · rw [Complex.add_re, torus_latticePt_re d m₁ m₂, torus_latticePt_re d n₁ n₂,
      torus_latticePt_re d (m₁ + n₁) (m₂ + n₂), Int.cast_add]
    ring
  · rw [Complex.add_im, torus_latticePt_im d m₁ m₂, torus_latticePt_im d n₁ n₂,
      torus_latticePt_im d (m₁ + n₁) (m₂ + n₂), Int.cast_add]
    ring

/-! ### The signed periodic difference -/

/-- `d · (x / d) = x`. -/
theorem torus_mul_div_cancel {d : ℝ} (hd : 0 < d) (x : ℝ) : d * (x / d) = x := by
  first
    | rw [← mul_div_assoc, mul_div_cancel_left₀ x hd.ne']
    | field_simp

/-- `sper d x = d · (x / d − round (x / d))`. -/
theorem torus_sper_eq_mul {d : ℝ} (hd : 0 < d) (x : ℝ) :
    sper d x = d * (x / d - (round (x / d) : ℝ)) := by
  unfold sper
  rw [mul_sub, torus_mul_div_cancel hd x]

/-- `|sper d x| ≤ d / 2`. -/
theorem abs_sper_le {d : ℝ} (hd : 0 < d) (x : ℝ) : |sper d x| ≤ d / 2 := by
  rw [torus_sper_eq_mul hd, abs_mul, abs_of_pos hd]
  have h : |x / d - (round (x / d) : ℝ)| ≤ 1 / 2 := abs_sub_round (x / d)
  calc d * |x / d - (round (x / d) : ℝ)| ≤ d * (1 / 2) := mul_le_mul_of_nonneg_left h hd.le
    _ = d / 2 := by ring

/-- `sper d` is invariant under `x ↦ x + d m`. -/
theorem sper_add_mul {d : ℝ} (hd : 0 < d) (x : ℝ) (m : ℤ) : sper d (x + d * m) = sper d x := by
  have h1 : (x + d * (m : ℝ)) / d = x / d + (m : ℝ) := by
    rw [add_div, mul_div_cancel_left₀ (m : ℝ) hd.ne']
  unfold sper
  rw [h1, round_add_intCast, Int.cast_add]
  ring

/-- `|sper d x|` is the distance from `x` to the lattice `dℤ`: `|sper d x| ≤ |x − d m|`. -/
theorem abs_sper_le_abs_sub {d : ℝ} (hd : 0 < d) (x : ℝ) (m : ℤ) : |sper d x| ≤ |x - d * m| := by
  have e : x - d * (m : ℝ) = d * (x / d - (m : ℝ)) := by
    rw [mul_sub, torus_mul_div_cancel hd x]
  rw [torus_sper_eq_mul hd, e, abs_mul, abs_mul, abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left (round_le (x / d) m) hd.le

/-- If `|x − d m| < d / 2` then `sper d x = x − d m`. -/
theorem sper_eq_of_abs_lt {d : ℝ} (hd : 0 < d) {x : ℝ} {m : ℤ} (h : |x - d * m| < d / 2) :
    sper d x = x - d * m := by
  have e : x - d * (m : ℝ) = d * (x / d - (m : ℝ)) := by
    rw [mul_sub, torus_mul_div_cancel hd x]
  have hlt : d * |x / d - (m : ℝ)| < d * (1 / 2) := by
    rw [e, abs_mul, abs_of_pos hd] at h
    calc d * |x / d - (m : ℝ)| < d / 2 := h
      _ = d * (1 / 2) := by ring
  have h2 : |x / d - (m : ℝ)| < 1 / 2 := lt_of_mul_lt_mul_left hlt hd.le
  have h3 := abs_lt.mp h2
  have hr : round (x / d) = m := by
    rw [round_eq_iff, Set.mem_Ico]
    constructor
    · linarith [h3.1, h3.2]
    · linarith [h3.1, h3.2]
  unfold sper
  rw [hr]

/-- `|sper d (−x)| = |sper d x|`. -/
theorem torus_abs_sper_neg {d : ℝ} (hd : 0 < d) (x : ℝ) : |sper d (-x)| = |sper d x| := by
  apply le_antisymm
  · have h := abs_sper_le_abs_sub hd (-x) (-(round (x / d)))
    have e : -x - d * (((-(round (x / d))) : ℤ) : ℝ) = -(sper d x) := by
      unfold sper
      rw [Int.cast_neg]
      ring
    rw [e, abs_neg] at h
    exact h
  · have h := abs_sper_le_abs_sub hd x (-(round (-x / d)))
    have e : x - d * (((-(round (-x / d))) : ℤ) : ℝ) = -(sper d (-x)) := by
      unfold sper
      rw [Int.cast_neg]
      ring
    rw [e, abs_neg] at h
    exact h

/-- `sper d (−x) ^ 2 = sper d x ^ 2`. -/
theorem torus_sq_sper_neg {d : ℝ} (hd : 0 < d) (x : ℝ) : sper d (-x) ^ 2 = sper d x ^ 2 := by
  rw [← sq_abs (sper d (-x)), torus_abs_sper_neg hd x, sq_abs]

/-- `sper d x ^ 2 ≤ (x − d m) ^ 2`. -/
theorem torus_sq_sper_le {d : ℝ} (hd : 0 < d) (x : ℝ) (m : ℤ) : sper d x ^ 2 ≤ (x - d * m) ^ 2 :=
  sq_le_sq.mpr (abs_sper_le_abs_sub hd x m)

/-- `sper d 0 = 0`. -/
theorem torus_sper_zero (d : ℝ) : sper d 0 = 0 := by
  unfold sper
  rw [zero_div, round_zero, Int.cast_zero, mul_zero, sub_zero]

/-! ### The torus distance -/

/-- The torus distance is nonnegative. -/
theorem torusDist_nonneg (d : ℝ) (z w : ℂ) : 0 ≤ torusDist d z w := by
  unfold torusDist
  exact Real.sqrt_nonneg _

/-- The torus distance is symmetric. -/
theorem torusDist_comm {d : ℝ} (hd : 0 < d) (z w : ℂ) : torusDist d z w = torusDist d w z := by
  unfold torusDist
  have e1 : w.re - z.re = -(z.re - w.re) := by ring
  have e2 : w.im - z.im = -(z.im - w.im) := by ring
  rw [e1, e2, torus_sq_sper_neg hd (z.re - w.re), torus_sq_sper_neg hd (z.im - w.im)]

/-- The torus distance vanishes on the diagonal. -/
theorem torusDist_self {d : ℝ} (hd : 0 < d) (z : ℂ) : torusDist d z z = 0 := by
  have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
  unfold torusDist
  first
    | rw [sub_self, sub_self, torus_sper_zero d, h0, Real.sqrt_zero]
    | simp [torus_sper_zero d]

/-- The torus distance is at most the planar distance to any lattice translate. -/
theorem torusDist_le_norm {d : ℝ} (hd : 0 < d) (z w : ℂ) (m₁ m₂ : ℤ) :
    torusDist d z w ≤ ‖z - w - latticePt d m₁ m₂‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, torus_sub_latticePt_re, torus_sub_latticePt_im]
  unfold torusDist
  exact Real.sqrt_le_sqrt (add_le_add (torus_sq_sper_le hd (z.re - w.re) m₁)
    (torus_sq_sper_le hd (z.im - w.im) m₂))

/-- The zero lattice point. -/
theorem torus_latticePt_zero (d : ℝ) : latticePt d 0 0 = 0 := by
  apply Complex.ext
  · first
      | rw [torus_latticePt_re, Int.cast_zero, mul_zero, Complex.zero_re]
      | simp [latticePt]
  · first
      | rw [torus_latticePt_im, Int.cast_zero, mul_zero, Complex.zero_im]
      | simp [latticePt]

/-- The torus distance is at most the planar distance. -/
theorem torusDist_le_norm_sub {d : ℝ} (hd : 0 < d) (z w : ℂ) : torusDist d z w ≤ ‖z - w‖ := by
  have h := torusDist_le_norm hd z w 0 0
  rw [torus_latticePt_zero d, sub_zero] at h
  exact h

/-- Locally (planar distance to a translate `< d / 2`) the torus distance is the planar one. -/
theorem torusDist_eq_norm_of_lt {d : ℝ} (hd : 0 < d) {z w : ℂ} {m₁ m₂ : ℤ}
    (h : ‖z - w - latticePt d m₁ m₂‖ < d / 2) : torusDist d z w = ‖z - w - latticePt d m₁ m₂‖ := by
  have hre : |z.re - w.re - d * m₁| < d / 2 := by
    have h' := Complex.abs_re_le_norm (z - w - latticePt d m₁ m₂)
    rw [torus_sub_latticePt_re] at h'
    linarith
  have him : |z.im - w.im - d * m₂| < d / 2 := by
    have h' := Complex.abs_im_le_norm (z - w - latticePt d m₁ m₂)
    rw [torus_sub_latticePt_im] at h'
    linarith
  unfold torusDist
  rw [sper_eq_of_abs_lt hd hre, sper_eq_of_abs_lt hd him, Complex.norm_eq_sqrt_sq_add_sq,
    torus_sub_latticePt_re, torus_sub_latticePt_im]

/-- The torus distance is invariant under lattice translates of the first argument. -/
theorem torusDist_add_latticePt_left {d : ℝ} (hd : 0 < d) (z w : ℂ) (m₁ m₂ : ℤ) :
    torusDist d (z + latticePt d m₁ m₂) w = torusDist d z w := by
  have e1 : (z + latticePt d m₁ m₂).re - w.re = (z.re - w.re) + d * m₁ := by
    rw [Complex.add_re, torus_latticePt_re]
    ring
  have e2 : (z + latticePt d m₁ m₂).im - w.im = (z.im - w.im) + d * m₂ := by
    rw [Complex.add_im, torus_latticePt_im]
    ring
  unfold torusDist
  rw [e1, e2, sper_add_mul hd (z.re - w.re) m₁, sper_add_mul hd (z.im - w.im) m₂]

/-- The nearest translate realizes the torus distance. -/
theorem norm_sub_nearLift (d : ℝ) (z w : ℂ) : ‖z - nearLift d z w‖ = torusDist d z w := by
  have e : z - nearLift d z w = ⟨sper d (z.re - w.re), sper d (z.im - w.im)⟩ := by
    unfold nearLift
    exact sub_sub_cancel _ _
  have h2 : ‖(⟨sper d (z.re - w.re), sper d (z.im - w.im)⟩ : ℂ)‖ = torusDist d z w :=
    Complex.norm_eq_sqrt_sq_add_sq _
  calc ‖z - nearLift d z w‖ = ‖(⟨sper d (z.re - w.re), sper d (z.im - w.im)⟩ : ℂ)‖ := by rw [e]
    _ = torusDist d z w := h2

/-- The nearest translate of `w` is a lattice translate of `w`. -/
theorem nearLift_eq_add_latticePt (d : ℝ) (z w : ℂ) :
    ∃ m₁ m₂ : ℤ, nearLift d z w = w + latticePt d m₁ m₂ := by
  refine ⟨round ((z.re - w.re) / d), round ((z.im - w.im) / d), ?_⟩
  apply Complex.ext
  · rw [Complex.add_re, torus_latticePt_re, torus_nearLift_re]
    unfold sper
    ring
  · rw [Complex.add_im, torus_latticePt_im, torus_nearLift_im]
    unfold sper
    ring

/-- The triangle inequality for the torus distance. -/
theorem torusDist_triangle {d : ℝ} (hd : 0 < d) (x y z : ℂ) :
    torusDist d x z ≤ torusDist d x y + torusDist d y z := by
  obtain ⟨m₁, m₂, hu⟩ := nearLift_eq_add_latticePt d x y
  obtain ⟨n₁, n₂, hv⟩ := nearLift_eq_add_latticePt d y z
  have h1 := norm_sub_nearLift d x y
  have h2 := norm_sub_nearLift d y z
  rw [hu] at h1
  rw [hv] at h2
  have e : x - z - latticePt d (m₁ + n₁) (m₂ + n₂) =
      (x - (y + latticePt d m₁ m₂)) + (y - (z + latticePt d n₁ n₂)) := by
    rw [← torus_latticePt_add d m₁ m₂ n₁ n₂]
    first
      | ring
      | abel
  calc torusDist d x z ≤ ‖x - z - latticePt d (m₁ + n₁) (m₂ + n₂)‖ := torusDist_le_norm hd x z _ _
    _ = ‖(x - (y + latticePt d m₁ m₂)) + (y - (z + latticePt d n₁ n₂))‖ := by rw [e]
    _ ≤ ‖x - (y + latticePt d m₁ m₂)‖ + ‖y - (z + latticePt d n₁ n₂)‖ := norm_add_le _ _
    _ = torusDist d x y + torusDist d y z := by rw [h1, h2]

/-! ### Merging balls on the torus -/

/-- The merged ball contains both balls (in centre-distance form). -/
theorem torusDist_torusMerge_left {d : ℝ} (hd : 0 < d) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (h : torusDist d c₁ c₂ ≤ r₁ + r₂) : torusDist d c₁ (torusMerge d c₁ c₂ r₁ r₂) ≤ r₂ := by
  have h' : ‖c₁ - nearLift d c₁ c₂‖ ≤ r₁ + r₂ := by
    rw [norm_sub_nearLift]
    exact h
  have hm : ‖mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂ - c₁‖ ≤ r₂ :=
    norm_mergeCenter_sub_left c₁ (nearLift d c₁ c₂) h₁ h₂ h'
  have e : torusMerge d c₁ c₂ r₁ r₂ = mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂ := rfl
  rw [e]
  calc torusDist d c₁ (mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂)
        ≤ ‖c₁ - mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂‖ := torusDist_le_norm_sub hd _ _
    _ = ‖mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂ - c₁‖ := norm_sub_rev _ _
    _ ≤ r₂ := hm

/-- The merged ball contains both balls (in centre-distance form), second ball. -/
theorem torusDist_torusMerge_right {d : ℝ} (hd : 0 < d) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (h : torusDist d c₁ c₂ ≤ r₁ + r₂) : torusDist d c₂ (torusMerge d c₁ c₂ r₁ r₂) ≤ r₁ := by
  obtain ⟨m₁, m₂, hL⟩ := nearLift_eq_add_latticePt d c₁ c₂
  have h' : ‖c₁ - nearLift d c₁ c₂‖ ≤ r₁ + r₂ := by
    rw [norm_sub_nearLift]
    exact h
  have hm : ‖mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂ - nearLift d c₁ c₂‖ ≤ r₁ :=
    norm_mergeCenter_sub_right c₁ (nearLift d c₁ c₂) h₁ h₂ h'
  have e : torusMerge d c₁ c₂ r₁ r₂ = mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂ := rfl
  have h1 : torusDist d c₂ (torusMerge d c₁ c₂ r₁ r₂) =
      torusDist d (nearLift d c₁ c₂) (torusMerge d c₁ c₂ r₁ r₂) := by
    rw [hL, torusDist_add_latticePt_left hd]
  rw [h1, e]
  calc torusDist d (nearLift d c₁ c₂) (mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂)
        ≤ ‖nearLift d c₁ c₂ - mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂‖ :=
          torusDist_le_norm_sub hd _ _
    _ = ‖mergeCenter c₁ (nearLift d c₁ c₂) r₁ r₂ - nearLift d c₁ c₂‖ := norm_sub_rev _ _
    _ ≤ r₁ := hm

/-! ### Plaquette centres -/

/-- Centre of the plaquette with integer lower-left corner `(q, r)`. -/
def plaqCenterZ (q r : ℤ) : ℂ := ⟨(q : ℝ) + 1 / 2, (r : ℝ) + 1 / 2⟩

/-- Real part of an integer plaquette centre. -/
theorem torus_plaqCenterZ_re (q r : ℤ) : (plaqCenterZ q r).re = (q : ℝ) + 1 / 2 := rfl

/-- Imaginary part of an integer plaquette centre. -/
theorem torus_plaqCenterZ_im (q r : ℤ) : (plaqCenterZ q r).im = (r : ℝ) + 1 / 2 := rfl

/-- `((q % d).toNat : ℝ) + 1/2 = (q + 1/2) + d · (−(q / d))`. -/
theorem torus_toNat_emod_cast {d : ℕ} (hd : 0 < d) (q : ℤ) :
    (((q % (d : ℤ)).toNat : ℕ) : ℝ) + 1 / 2 =
      ((q : ℝ) + 1 / 2) + (d : ℝ) * (((-(q / (d : ℤ))) : ℤ) : ℝ) := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : (((q % (d : ℤ)).toNat : ℕ) : ℤ) = q % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg q hd')
  have h2 : q % (d : ℤ) + (d : ℤ) * (q / (d : ℤ)) = q := Int.emod_add_mul_ediv q d
  have h3 : (((q % (d : ℤ)).toNat : ℕ) : ℝ) = ((((q % (d : ℤ)).toNat : ℕ) : ℤ) : ℝ) :=
    (Int.cast_natCast _).symm
  have h4 : ((q % (d : ℤ) : ℤ) : ℝ) + (d : ℝ) * ((q / (d : ℤ) : ℤ) : ℝ) = (q : ℝ) := by
    have h5 : (((q % (d : ℤ) + (d : ℤ) * (q / (d : ℤ)) : ℤ)) : ℝ) = (q : ℝ) := by rw [h2]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h5
    exact h5
  rw [h3, h1, Int.cast_neg, mul_neg]
  linarith

/-- Reducing the indices mod `d` moves the centre by a lattice vector. -/
theorem plaqCenter_emod {d : ℕ} (hd : 0 < d) (q r : ℤ) :
    ∃ m₁ m₂ : ℤ, plaqCenter ((q % d).toNat, (r % d).toNat) = plaqCenterZ q r + latticePt d m₁ m₂ := by
  refine ⟨-(q / (d : ℤ)), -(r / (d : ℤ)), ?_⟩
  apply Complex.ext
  · rw [torus_plaqCenter_re, Complex.add_re, torus_plaqCenterZ_re, torus_latticePt_re]
    exact torus_toNat_emod_cast hd q
  · rw [torus_plaqCenter_im, Complex.add_im, torus_plaqCenterZ_im, torus_latticePt_im]
    exact torus_toNat_emod_cast hd r

/-- Centres of vertically adjacent plaquettes are at torus distance `≤ 1`. -/
theorem torusDist_plaqCenterZ_sub_r {d : ℝ} (hd : 0 < d) (q r : ℤ) :
    torusDist d (plaqCenterZ q r) (plaqCenterZ q (r - 1)) ≤ 1 := by
  have e1 : (plaqCenterZ q r - plaqCenterZ q (r - 1)).re = 0 := by
    rw [Complex.sub_re, torus_plaqCenterZ_re q r, torus_plaqCenterZ_re q (r - 1)]
    ring
  have e2 : (plaqCenterZ q r - plaqCenterZ q (r - 1)).im = 1 := by
    rw [Complex.sub_im, torus_plaqCenterZ_im q r, torus_plaqCenterZ_im q (r - 1), Int.cast_sub,
      Int.cast_one]
    ring
  have h01 : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  calc torusDist d (plaqCenterZ q r) (plaqCenterZ q (r - 1))
        ≤ ‖plaqCenterZ q r - plaqCenterZ q (r - 1)‖ := torusDist_le_norm_sub hd _ _
    _ = Real.sqrt ((plaqCenterZ q r - plaqCenterZ q (r - 1)).re ^ 2 +
          (plaqCenterZ q r - plaqCenterZ q (r - 1)).im ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
    _ = 1 := by rw [e1, e2, h01, Real.sqrt_one]

/-- Centres of horizontally adjacent plaquettes are at torus distance `≤ 1`. -/
theorem torusDist_plaqCenterZ_sub_q {d : ℝ} (hd : 0 < d) (q r : ℤ) :
    torusDist d (plaqCenterZ q r) (plaqCenterZ (q - 1) r) ≤ 1 := by
  have e1 : (plaqCenterZ q r - plaqCenterZ (q - 1) r).re = 1 := by
    rw [Complex.sub_re, torus_plaqCenterZ_re q r, torus_plaqCenterZ_re (q - 1) r, Int.cast_sub,
      Int.cast_one]
    ring
  have e2 : (plaqCenterZ q r - plaqCenterZ (q - 1) r).im = 0 := by
    rw [Complex.sub_im, torus_plaqCenterZ_im q r, torus_plaqCenterZ_im (q - 1) r]
    ring
  have h10 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  calc torusDist d (plaqCenterZ q r) (plaqCenterZ (q - 1) r)
        ≤ ‖plaqCenterZ q r - plaqCenterZ (q - 1) r‖ := torusDist_le_norm_sub hd _ _
    _ = Real.sqrt ((plaqCenterZ q r - plaqCenterZ (q - 1) r).re ^ 2 +
          (plaqCenterZ q r - plaqCenterZ (q - 1) r).im ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
    _ = 1 := by rw [e1, e2, h10, Real.sqrt_one]

/-- Points of a plaquette square are within `1` of its centre on the torus. -/
theorem torusDist_le_one_of_mem_plaqSquare {d : ℝ} (hd : 0 < d) {p : ℕ × ℕ} {z : ℂ}
    (hz : z ∈ plaqSquare p.1 p.2) : torusDist d z (plaqCenter p) ≤ 1 := by
  have hz' : (((p.1 : ℕ) : ℤ) : ℝ) ≤ z.re ∧ z.re < (((p.1 : ℕ) : ℤ) : ℝ) + 1 ∧
      (((p.2 : ℕ) : ℤ) : ℝ) ≤ z.im ∧ z.im < (((p.2 : ℕ) : ℤ) : ℝ) + 1 := hz
  rw [Int.cast_natCast p.1, Int.cast_natCast p.2] at hz'
  obtain ⟨h1, h2, h3, h4⟩ := hz'
  have hre : (z - plaqCenter p).re ^ 2 ≤ 1 / 4 := by
    rw [Complex.sub_re, torus_plaqCenter_re']
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le)]
  have him : (z - plaqCenter p).im ^ 2 ≤ 1 / 4 := by
    rw [Complex.sub_im, torus_plaqCenter_im']
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4.le)]
  have hsum : (z - plaqCenter p).re ^ 2 + (z - plaqCenter p).im ^ 2 ≤ 1 := by linarith
  calc torusDist d z (plaqCenter p) ≤ ‖z - plaqCenter p‖ := torusDist_le_norm_sub hd z (plaqCenter p)
    _ = Real.sqrt ((z - plaqCenter p).re ^ 2 + (z - plaqCenter p).im ^ 2) :=
        Complex.norm_eq_sqrt_sq_add_sq _
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum
    _ = 1 := Real.sqrt_one

end BLT

end

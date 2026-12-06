module

public import BLTAudit.Basic
public import BLTAudit.PhasePerturbation
public import BLTAudit.GaussPhaseNearZero
public import BLTAudit.VortexModelSum

@[expose] public section

/-!
# I2. The Gaussian phase is the model phase times a Lipschitz unimodular factor (§3.2)

Paper §3.2, (U5)–(U6): near the zero `z₀`, `F (z₀ + z) / (a z) = H(z) = 1 + O(r)` with `|∇H| ≤ C`,
so `e^{−iα} F/|F| = V(z) B(z)` with `B = H/|H|` unimodular, `|B − 1| ≤ C r` and `|∇B| ≤ C`. Here
`θ = thetaI = jacobiTheta₂ · I` (H6), `D = dslope θ z₀` (entire, since `θ` is entire and
`θ z₀ = 0`), `gridPt` is the grid point of H16a and `vortexPhase d q r = ph (gridPt q r − z₀)` is the
model phase `V` on the grid (H16df). Proved here:

* `gaussPhase_eq_vortexPhase_mul`: `gaussPhase d q r = vortexPhase d q r * ph (D (gridPt q r))` for
  every `d ≥ 1` and all `q r` (an exact identity: `ph (gaussZak x y) = ph (θ z)` with `z = y − x i`,
  `θ z = (z − z₀) · D z`, and `ph` is multiplicative; at a grid point equal to `z₀` both sides are
  `0`);
* `ph_dslope_factor_near_zero`: there are `ρ₀ > 0` and `L ≥ 0` such that on the disk
  `‖z − z₀‖ < ρ₀` the factor `ph (D z)` is unimodular and `‖ph (D z) − ph (D w)‖ ≤ L ‖z − w‖`;
* `ph_dslope_lipschitz`: the Lipschitz half of the same, the statement of item I2.

The proof takes `D` to be `ContDiff` (Mathlib's `Differentiable.contDiff` for holomorphic
functions), hence Lipschitz near `z₀` (`ContDiffAt.exists_lipschitzOnWith`), and bounded below by
`‖θ′(z₀)‖ / 2` near `z₀` by continuity (`D z₀ = θ′(z₀) ≠ 0`); then `norm_ph_sub_ph_le` of H11 gives
`L = 4 K / ‖θ′(z₀)‖` for a Lipschitz constant `K` of `D`. `ρ₀`, `K` and `L` are not explicit.

What this file does NOT prove: any statement about edges or sums (I3 compares the edges of `U` and
`V` over the annulus), the sites away from the zero (I4), or the seam edges; so (U4), (U7), (3.3),
[HV₂], [HV], [HU] and Proposition 3.1 are not proved here, and the file proves nothing toward [HL],
Theorem 4.1 or Theorem 1.1: H3 and H14 keep these as named hypotheses.
-/

noncomputable section

open Topology

namespace BLT

variable {d : ℕ} [NeZero d]

/-- **I2, the factorization.** The Gaussian phase on the grid is the model phase `V` times the phase
of `D = dslope θ z₀` at the grid point. -/
theorem gaussPhase_eq_vortexPhase_mul (q r : ZMod d) :
    gaussPhase d q r = vortexPhase d q r * ph (dslope thetaI zakZeroPt (gridPt q r)) := by
  have e : gaussPhase d q r = ph (thetaI (gridPt q r)) := by
    first
      | exact ph_gaussZak _ _
      | (unfold gaussPhase; rw [ph_gaussZak]; rfl)
  rw [e, thetaI_eq_sub_mul_dslope]
  unfold vortexPhase
  exact ph_mul _ _

/-- Near the zero, `ph ∘ D` is unimodular and Lipschitz, `D = dslope θ z₀`. -/
theorem ph_dslope_factor_near_zero :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ L : ℝ, 0 ≤ L ∧
      (∀ z : ℂ, ‖z - zakZeroPt‖ < ρ₀ → ‖ph (dslope thetaI zakZeroPt z)‖ = 1) ∧
      ∀ z w : ℂ, ‖z - zakZeroPt‖ < ρ₀ → ‖w - zakZeroPt‖ < ρ₀ →
        ‖ph (dslope thetaI zakZeroPt z) - ph (dslope thetaI zakZeroPt w)‖ ≤ L * ‖z - w‖ := by
  set D : ℂ → ℂ := dslope thetaI zakZeroPt with hD
  have hdiff : Differentiable ℂ D := by
    have hu : (Set.univ : Set ℂ) ∈ 𝓝 zakZeroPt := Filter.univ_mem
    have hd : DifferentiableOn ℂ thetaI Set.univ := differentiable_thetaI.differentiableOn
    exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope hu).mpr hd)
  have hcd : ContDiffAt ℂ 1 D zakZeroPt := hdiff.contDiff.contDiffAt
  obtain ⟨K, t, ht, hK⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  have hm : 0 < ‖D zakZeroPt‖ := by
    rw [hD, dslope_thetaI_zakZeroPt]
    exact norm_pos_iff.mpr thetaI'_zakZeroPt_ne_zero
  have hcz : ContinuousAt D zakZeroPt := hdiff.continuous.continuousAt
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hcz (‖D zakZeroPt‖ / 2) (half_pos hm)
  -- lower bound for `‖D‖` on the disk
  have hlow : ∀ w : ℂ, ‖w - zakZeroPt‖ < min ε δ → ‖D zakZeroPt‖ / 2 ≤ ‖D w‖ := by
    intro w hw
    have hwδ : dist w zakZeroPt < δ := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hw (min_le_right _ _)
    have h1 := hcont hwδ
    rw [dist_eq_norm] at h1
    have h2 : ‖D zakZeroPt‖ - ‖D w‖ ≤ ‖D zakZeroPt - D w‖ := by
      first
        | exact norm_sub_norm_le _ _
        | exact (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
    have h3 : ‖D zakZeroPt - D w‖ = ‖D w - D zakZeroPt‖ := norm_sub_rev _ _
    linarith
  have hmem : ∀ w : ℂ, ‖w - zakZeroPt‖ < min ε δ → w ∈ t := by
    intro w hw
    have hb : w ∈ Metric.ball zakZeroPt ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hw (min_le_left _ _)
    exact hεt hb
  refine ⟨min ε δ, lt_min hε hδ, 4 * (K : ℝ) / ‖D zakZeroPt‖, by positivity, ?_, ?_⟩
  · intro z hz
    exact norm_ph (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm) (hlow z hz)))
  · intro z w hz hw
    have hDw := hlow w hw
    have hDw0 : D w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm) hDw)
    have hlip : ‖D z - D w‖ ≤ (K : ℝ) * ‖z - w‖ := by
      have h := hK.dist_le_mul z (hmem z hz) w (hmem w hw)
      rwa [dist_eq_norm, dist_eq_norm] at h
    calc ‖ph (D z) - ph (D w)‖ ≤ 2 * ‖D z - D w‖ / ‖D w‖ := norm_ph_sub_ph_le hDw0
      _ ≤ 2 * ((K : ℝ) * ‖z - w‖) / (‖D zakZeroPt‖ / 2) :=
          div_le_div₀ (by positivity) (by linarith) (half_pos hm) hDw
      _ = 4 * (K : ℝ) / ‖D zakZeroPt‖ * ‖z - w‖ := by
          have hm' : ‖D zakZeroPt‖ ≠ 0 := hm.ne'
          first
            | ring
            | (field_simp; ring)
            | field_simp

/-- **I2, the Lipschitz factor.** There are `ρ₀ > 0` and `L ≥ 0` with
`‖ph (D z) − ph (D w)‖ ≤ L ‖z − w‖` for `z`, `w` within `ρ₀` of `z₀`, `D = dslope θ z₀`. -/
theorem ph_dslope_lipschitz :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ z w : ℂ, ‖z - zakZeroPt‖ < ρ₀ → ‖w - zakZeroPt‖ < ρ₀ →
        ‖ph (dslope thetaI zakZeroPt z) - ph (dslope thetaI zakZeroPt w)‖ ≤ L * ‖z - w‖ := by
  obtain ⟨ρ₀, hρ₀, L, hL, -, h⟩ := ph_dslope_factor_near_zero
  exact ⟨ρ₀, hρ₀, L, hL, h⟩

end BLT

end

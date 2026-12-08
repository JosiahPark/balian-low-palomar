module

public import BLTAudit.Basic
public import BLTAudit.Candidates
public import BLTAudit.GaussVortexZak
public import BLTAudit.GaussZeroUniqueProof
public import BLTAudit.SitePerturbation

@[expose] public section

/-!
# O2. The Gaussian phase array with its zero replaced by `1`, for every `d`

`gaussPhase d q r = ph (F (r / d, (-q) / d))` (H2), with `F = gaussZak` and `ph 0 = 0`. For odd `d`
the grid misses the zero `(1/2, 1/2)` of `F` (H2, with K3), so the array has unit modulus and the
Gaussian trial window is admissible. For even `d` the grid point `q = r = d/2` hits the zero, the
array vanishes there, and the trial window is not admissible. This file defines:

* `patchZero u` (each zero entry of `u` replaced by `1`), `gaussPhaseP d = patchZero (gaussPhase d)`
  and the window `gaussCandP d = Z⁻¹ (d⁻¹ gaussPhaseP d)`;

and proves, for every `d ≥ 1`, with no named hypothesis:

* `ph_eq_zero_iff`: `ph w = 0 ↔ w = 0`;
* `norm_gaussPhaseP`: `gaussPhaseP d` has unit modulus;
* `gaussCandP_admissible`: `gaussCandP d` is admissible (`zakInv_admissible`, H1);
* `gaussCandP_scaledEnergy_eq`: `scaledEnergy (gaussCandP d) = zakEnergy d (zakExt d (gaussPhaseP d))`
  (`scaledEnergy_zakInv`, H5);
* `gaussPhase_eq_zero_iff`: the array vanishes at `(q, r)` exactly when `r / d = 1/2` and
  `(-q) / d = 1/2` (`gaussZak_eq_zero_iff_half`, K3);
* `card_diffSites_gauss_le_one`: the patch changes at most one site (`diffSites` of O1);
* `gaussPhaseP_eq_of_odd`: for odd `d` it changes nothing, `gaussPhaseP d = gaussPhase d`.

What this file does NOT prove: any bound on the energy of `gaussCandP d` (that is O3), and so
nothing toward (U4), Theorem 4.1 or Theorem 1.1 of the paper by itself.
-/

noncomputable section

open scoped Real

namespace BLT

/-- `ph w = 0` exactly when `w = 0`. -/
theorem ph_eq_zero_iff (w : ℂ) : ph w = 0 ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    have h1 : ‖ph w‖ = 1 := norm_ph hw
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  · intro hw
    rw [hw]
    unfold ph
    simp

section Patch

variable {d : ℕ}

open Classical in
/-- The array `u` with each zero entry replaced by `1`. -/
def patchZero (u : ZMod d → ZMod d → ℂ) (q r : ZMod d) : ℂ :=
  if u q r = 0 then 1 else u q r

/-- Where `u` does not vanish, the patch leaves it alone. -/
theorem patchZero_of_ne {u : ZMod d → ZMod d → ℂ} {q r : ZMod d} (h : u q r ≠ 0) :
    patchZero u q r = u q r := by
  unfold patchZero
  rw [if_neg h]

/-- The patch changes `u` exactly at its zeros. -/
theorem patchZero_ne_iff (u : ZMod d → ZMod d → ℂ) (q r : ZMod d) :
    patchZero u q r ≠ u q r ↔ u q r = 0 := by
  unfold patchZero
  by_cases h : u q r = 0
  · rw [if_pos h, h]
    exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- If every nonzero entry of `u` has unit modulus, the patched array has unit modulus. -/
theorem norm_patchZero (u : ZMod d → ZMod d → ℂ) (hu : ∀ q r, u q r ≠ 0 → ‖u q r‖ = 1)
    (q r : ZMod d) : ‖patchZero u q r‖ = 1 := by
  unfold patchZero
  by_cases h : u q r = 0
  · rw [if_pos h, norm_one]
  · rw [if_neg h]
    exact hu q r h

end Patch

section Defs

variable (d : ℕ) [NeZero d]

/-- **O2.** The Gaussian phase array with its zero (the site `q = r = d/2` for even `d`) replaced by
`1`. -/
def gaussPhaseP : ZMod d → ZMod d → ℂ := patchZero (gaussPhase d)

/-- **O2.** The patched Gaussian trial window `Z⁻¹ (d⁻¹ gaussPhaseP)`. -/
def gaussCandP : ZMod (d * d) → ℂ := zakInv (fun q r => (d : ℂ)⁻¹ * gaussPhaseP d q r)

end Defs

variable {d : ℕ} [NeZero d]

/-- A nonzero entry of the Gaussian phase array has unit modulus. -/
theorem norm_gaussPhase_of_ne (q r : ZMod d) (h : gaussPhase d q r ≠ 0) :
    ‖gaussPhase d q r‖ = 1 := by
  unfold gaussPhase at h ⊢
  exact norm_ph fun hw => h ((ph_eq_zero_iff _).mpr hw)

/-- **O2.** The patched Gaussian phase array has unit modulus, for every `d`. -/
theorem norm_gaussPhaseP (q r : ZMod d) : ‖gaussPhaseP d q r‖ = 1 :=
  norm_patchZero (gaussPhase d) (fun q r h => norm_gaussPhase_of_ne q r h) q r

/-- **O2.** The patched Gaussian trial window is admissible, for every `d`. -/
theorem gaussCandP_admissible : Admissible (gaussCandP d) :=
  zakInv_admissible (gaussPhaseP d) fun q r => norm_gaussPhaseP q r

/-- **O2.** Its rescaled energy is the Zak energy of the patched array. -/
theorem gaussCandP_scaledEnergy_eq :
    scaledEnergy (gaussCandP d) = zakEnergy d (zakExt d (gaussPhaseP d)) := by
  unfold gaussCandP
  exact scaledEnergy_zakInv (gaussPhaseP d)

/-- **O2.** Where the Gaussian phase array vanishes (K3). -/
theorem gaussPhase_eq_zero_iff (q r : ZMod d) :
    gaussPhase d q r = 0 ↔ ((r.val : ℝ) / (d : ℝ) = 1 / 2 ∧ ((-q).val : ℝ) / (d : ℝ) = 1 / 2) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hx0 : (0 : ℝ) ≤ (r.val : ℝ) / (d : ℝ) := by positivity
  have hx1 : (r.val : ℝ) / (d : ℝ) < 1 := by
    rw [div_lt_one hd]
    exact_mod_cast ZMod.val_lt r
  have hy0 : (0 : ℝ) ≤ ((-q).val : ℝ) / (d : ℝ) := by positivity
  have hy1 : ((-q).val : ℝ) / (d : ℝ) < 1 := by
    rw [div_lt_one hd]
    exact_mod_cast ZMod.val_lt (-q)
  unfold gaussPhase
  rw [ph_eq_zero_iff]
  exact gaussZak_eq_zero_iff_half _ _ hx0 hx1 hy0 hy1

/-- `x / d = y / d` forces `x = y` for natural numbers `x`, `y`. -/
theorem natCast_eq_of_div_eq {x y : ℕ} (h : (x : ℝ) / (d : ℝ) = (y : ℝ) / (d : ℝ)) : x = y := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have e1 : (x : ℝ) / (d : ℝ) * (d : ℝ) = (x : ℝ) := by
    first
      | exact div_mul_cancel₀ (x : ℝ) hd
      | field_simp
  have e2 : (y : ℝ) / (d : ℝ) * (d : ℝ) = (y : ℝ) := by
    first
      | exact div_mul_cancel₀ (y : ℝ) hd
      | field_simp
  have h' : (x : ℝ) = (y : ℝ) := by
    rw [← e1, ← e2, h]
  exact_mod_cast h'

/-- **O2.** The patch changes at most one site, for every `d`. -/
theorem card_diffSites_gauss_le_one : (diffSites (gaussPhase d) (gaussPhaseP d)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' : gaussPhase d a.1 a.2 = 0 :=
    (patchZero_ne_iff (gaussPhase d) a.1 a.2).mp (mem_diffSites.mp ha)
  have hb' : gaussPhase d b.1 b.2 = 0 :=
    (patchZero_ne_iff (gaussPhase d) b.1 b.2).mp (mem_diffSites.mp hb)
  obtain ⟨ha1, ha2⟩ := (gaussPhase_eq_zero_iff a.1 a.2).mp ha'
  obtain ⟨hb1, hb2⟩ := (gaussPhase_eq_zero_iff b.1 b.2).mp hb'
  have hr : a.2.val = b.2.val := natCast_eq_of_div_eq (ha1.trans hb1.symm)
  have hq : (-a.1).val = (-b.1).val := natCast_eq_of_div_eq (ha2.trans hb2.symm)
  exact Prod.ext (neg_injective (ZMod.val_injective d hq)) (ZMod.val_injective d hr)

/-- **O2.** For odd `d` the patch changes nothing. -/
theorem gaussPhaseP_eq_of_odd (hodd : Odd d) : gaussPhaseP d = gaussPhase d := by
  funext q r
  show patchZero (gaussPhase d) q r = gaussPhase d q r
  apply patchZero_of_ne
  unfold gaussPhase
  exact fun h => gaussZak_grid_ne_zero gaussZeroUnique hodd q r ((ph_eq_zero_iff _).mp h)

end BLT

end

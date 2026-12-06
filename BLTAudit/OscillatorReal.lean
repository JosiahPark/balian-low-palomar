module

public import BLTAudit.Basic
public import BLTAudit.RealQuadForm
public import BLTAudit.OscillatorOperator

@[expose] public section

/-!
# L4e1. `Q_d` as a symmetric real operator

The repository has `G_N` on complex vectors (`gStd`), its real form `gStdR` (D4a) and `Q_d = d² G_{d²}` on complex vectors
(`oscQ`, L3a). Mathlib's eigenvalues (`LinearMap.IsSymmetric.eigenvalues`, used in L4c and L5a) need a symmetric linear map on
a finite-dimensional real inner product space. This file proves:

* `sum_mul_gStdR_comm`: `∑_j x_j (G y)_j = ∑_j (G x)_j y_j` for real `x, y` (the shifts `j ↦ j ± 1` are bijections of `ZMod N`);
* `gStdRL`, `gStdRL_apply`, `gStdRL_isSymmetric`: `G_N` as a linear map on `EuclideanSpace ℝ (ZMod N)`, and it is symmetric;
* `oscQR`, `oscQR_apply`, `oscQR_isSymmetric`: `Q_d = d² G_{d²}` as a symmetric linear map on `EuclideanSpace ℝ (ZMod (d * d))`;
* `re_ip_oscQ_eq_inner`: `Re ⟨u, Q_d v⟩ = ⟪u, oscQR d v⟫` for real `u, v` (the complex vectors `j ↦ (u j : ℂ)`);
* `re_ip_ofReal_eq_inner`, `norm_sq_eq_sum_sq`: `Re ⟨u, v⟩ = ⟪u, v⟫` and `‖u‖² = ∑_j u_j²`.

What this file does NOT prove: anything about the eigenvalues of `oscQR d` (L4e2, L4h); nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

open Finset

variable {N : ℕ} [NeZero N]

/-- `G_N` is symmetric on real vectors: `∑_j x_j (G y)_j = ∑_j (G x)_j y_j`. -/
theorem sum_mul_gStdR_comm (x y : ZMod N → ℝ) :
    ∑ j, x j * gStdR y j = ∑ j, gStdR x j * y j := by
  have e1 : ∀ j, x j * gStdR y j = oscDiag N j * x j * y j - x j * y (j - 1) - x j * y (j + 1) :=
    fun j => by simp only [gStdR]; ring
  have e2 : ∀ j, gStdR x j * y j = oscDiag N j * x j * y j - x (j - 1) * y j - x (j + 1) * y j :=
    fun j => by simp only [gStdR]; ring
  have h1 : ∑ j, x j * y (j - 1) = ∑ j, x (j + 1) * y j :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ (fun j => by simp [sub_add_cancel])
  have h2 : ∑ j, x j * y (j + 1) = ∑ j, x (j - 1) * y j :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun j => by simp [add_sub_cancel_right])
  simp only [e1, e2, sum_sub_distrib]
  rw [h1, h2]
  ring

/-- `G_N` as a linear map on `EuclideanSpace ℝ (ZMod N)`. -/
def gStdRL (N : ℕ) [NeZero N] : EuclideanSpace ℝ (ZMod N) →ₗ[ℝ] EuclideanSpace ℝ (ZMod N) where
  toFun u := WithLp.toLp 2 (gStdR (fun j => u j))
  map_add' u v := by
    refine PiLp.ext (fun j => ?_)
    simp only [PiLp.toLp_apply, PiLp.add_apply, gStdR]
    ring
  map_smul' c u := by
    refine PiLp.ext (fun j => ?_)
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, gStdR]
    ring

theorem gStdRL_apply (u : EuclideanSpace ℝ (ZMod N)) (j : ZMod N) :
    gStdRL N u j = gStdR (fun i => u i) j := rfl

theorem gStdRL_isSymmetric : (gStdRL N).IsSymmetric := by
  intro u v
  have h := sum_mul_gStdR_comm (fun i => u i) (fun i => v i)
  calc inner ℝ (gStdRL N u) v = ∑ i, gStdR (fun i => u i) i * v i := by
        rw [PiLp.inner_apply]
        refine sum_congr rfl (fun i _ => ?_)
        simp only [RCLike.inner_apply, conj_trivial, gStdRL_apply]
        ring
    _ = ∑ i, u i * gStdR (fun i => v i) i := h.symm
    _ = inner ℝ u (gStdRL N v) := by
        rw [PiLp.inner_apply]
        refine sum_congr rfl (fun i _ => ?_)
        simp only [RCLike.inner_apply, conj_trivial, gStdRL_apply]
        ring

/-- `Q_d = d² G_{d²}` as a linear map on `EuclideanSpace ℝ (ZMod (d * d))`. -/
def oscQR (d : ℕ) [NeZero (d * d)] :
    EuclideanSpace ℝ (ZMod (d * d)) →ₗ[ℝ] EuclideanSpace ℝ (ZMod (d * d)) :=
  ((d : ℝ) ^ 2) • gStdRL (d * d)

theorem oscQR_apply (d : ℕ) [NeZero (d * d)] (u : EuclideanSpace ℝ (ZMod (d * d))) (j : ZMod (d * d)) :
    oscQR d u j = (d : ℝ) ^ 2 * gStdR (fun i => u i) j := by
  simp only [oscQR, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, gStdRL_apply]

theorem oscQR_isSymmetric (d : ℕ) [NeZero (d * d)] : (oscQR d).IsSymmetric :=
  gStdRL_isSymmetric.smul (conj_trivial _)

/-- `Re ⟨u, Q_d v⟩ = ⟪u, oscQR d v⟫` for real vectors. -/
theorem re_ip_oscQ_eq_inner (d : ℕ) [NeZero (d * d)] (u v : EuclideanSpace ℝ (ZMod (d * d))) :
    (ip (fun j => ((u j : ℝ) : ℂ)) (oscQ d (fun j => ((v j : ℝ) : ℂ)))).re =
      inner ℝ u (oscQR d v) := by
  rw [ip_oscQ, Complex.re_ofReal_mul]
  simp only [ip]
  rw [Complex.re_sum, PiLp.inner_apply, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [gStd_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, oscQR_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `Re ⟨u, v⟩ = ⟪u, v⟫` for real vectors. -/
theorem re_ip_ofReal_eq_inner (u v : EuclideanSpace ℝ (ZMod N)) :
    (ip (fun j => ((u j : ℝ) : ℂ)) (fun j => ((v j : ℝ) : ℂ))).re = inner ℝ u v := by
  simp only [ip]
  rw [Complex.re_sum, PiLp.inner_apply]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `‖u‖² = ∑_j u_j²`. -/
theorem norm_sq_eq_sum_sq (u : EuclideanSpace ℝ (ZMod N)) : ‖u‖ ^ 2 = ∑ j, u j ^ 2 :=
  EuclideanSpace.real_norm_sq_eq u

end BLT

end

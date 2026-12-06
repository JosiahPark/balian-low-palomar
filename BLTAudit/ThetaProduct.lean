module

public import BLTAudit.Basic

@[expose] public section

/-!
# K2a. The half product of the triple product converges and is entire

With `ρ = e^{−π}`, this file defines the half product of the Jacobi triple product in the variable
`z`,

  `thetaHalfProd z = ∏' k : ℕ, (1 + ρ^{2k+1} e^{2πiz})`,

(the term `ρ^{2k+1} e^{2πiz}` is `thetaHalfTerm k z`) and proves:

* `thetaRho_pos`, `thetaRho_lt_one`: `0 < ρ < 1`; `summable_rho_pow`: `∑ ρ^{2k+1} < ∞`;
* `norm_thetaHalfTerm`: `‖ρ^{2k+1} e^{2πiz}‖ = ρ^{2k+1} ‖e^{2πiz}‖`, and
  `summable_norm_thetaHalfTerm`: these norms are summable for every `z`;
* `multipliable_thetaHalfProd`, `hasProd_thetaHalfProd`: the product converges for every `z`
  (Mathlib's `multipliable_one_add_of_summable`);
* `hasProdLocallyUniformlyOn_thetaHalfProd`: it converges locally uniformly on `ℂ` (on a compact
  set `‖e^{2πiz}‖ ≤ M`, so the terms are dominated by `M ρ^{2k+1}`;
  `Summable.hasProdUniformlyOn_nat_one_add`), as Mathlib does for the eta product;
* `differentiable_thetaHalfProd`, `continuous_thetaHalfProd`: the half product is entire
  (`TendstoLocallyUniformlyOn.differentiableOn`).

What this file does NOT prove: the shift identity and the zeros of the half product (K2b), the
product `thetaHalfProd z * thetaHalfProd (−z)` and its relation to `θ` (K2c–K2f), where the zeros
of `θ` are (K2), [HZ] (K3), and so nothing toward [HU], [HL], Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-- `ρ = e^{−π}`. -/
def thetaRho : ℝ := Real.exp (-Real.pi)

theorem thetaRho_pos : 0 < thetaRho := Real.exp_pos _

theorem thetaRho_lt_one : thetaRho < 1 := by
  unfold thetaRho
  first
    | exact Real.exp_lt_one.mpr (by linarith [Real.pi_pos])
    | (rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]))

/-- The `k`-th term `ρ^{2k+1} e^{2πiz}` of the half product. -/
def thetaHalfTerm (k : ℕ) (z : ℂ) : ℂ :=
  ((thetaRho ^ (2 * k + 1) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)

/-- The half product `∏' k, (1 + ρ^{2k+1} e^{2πiz})`. -/
def thetaHalfProd (z : ℂ) : ℂ := ∏' k : ℕ, (1 + thetaHalfTerm k z)

theorem summable_rho_pow : Summable (fun k : ℕ => thetaRho ^ (2 * k + 1)) := by
  have h0 : 0 ≤ thetaRho ^ 2 := sq_nonneg _
  have h1 : thetaRho ^ 2 < 1 := by
    have h := thetaRho_pos
    have h' := thetaRho_lt_one
    nlinarith
  have hg := (summable_geometric_of_lt_one h0 h1).mul_left thetaRho
  refine hg.congr fun k => ?_
  ring

theorem norm_thetaHalfTerm (k : ℕ) (z : ℂ) :
    ‖thetaHalfTerm k z‖ =
      thetaRho ^ (2 * k + 1) * ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ := by
  unfold thetaHalfTerm
  have hr : 0 ≤ thetaRho ^ (2 * k + 1) := (pow_pos thetaRho_pos _).le
  first
    | rw [norm_mul, Complex.norm_of_nonneg hr]
    | rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]

theorem summable_norm_thetaHalfTerm (z : ℂ) : Summable (fun k : ℕ => ‖thetaHalfTerm k z‖) :=
  (summable_rho_pow.mul_right ‖Complex.exp (2 * Real.pi * Complex.I * z)‖).congr
    fun k => (norm_thetaHalfTerm k z).symm

/-- **K2a.** The half product converges at every `z`. -/
theorem multipliable_thetaHalfProd (z : ℂ) :
    Multipliable (fun k : ℕ => 1 + thetaHalfTerm k z) :=
  multipliable_one_add_of_summable (summable_norm_thetaHalfTerm z)

theorem hasProd_thetaHalfProd (z : ℂ) :
    HasProd (fun k : ℕ => 1 + thetaHalfTerm k z) (thetaHalfProd z) :=
  (multipliable_thetaHalfProd z).hasProd

theorem differentiable_thetaHalfTerm (k : ℕ) : Differentiable ℂ (thetaHalfTerm k) := by
  have h : thetaHalfTerm k = fun z : ℂ =>
      ((thetaRho ^ (2 * k + 1) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) := rfl
  rw [h]
  fun_prop

/-- **K2a.** The half product converges locally uniformly on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_thetaHalfProd :
    HasProdLocallyUniformlyOn (fun (k : ℕ) (z : ℂ) => 1 + thetaHalfTerm k z) thetaHalfProd
      Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (Continuous.continuousOn
      (by fun_prop : Continuous fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z)))
  refine Summable.hasProdUniformlyOn_nat_one_add hK (summable_rho_pow.mul_right M)
    (Filter.Eventually.of_forall fun k z hz => ?_)
    (fun k => (differentiable_thetaHalfTerm k).continuous.continuousOn)
  show ‖thetaHalfTerm k z‖ ≤ thetaRho ^ (2 * k + 1) * M
  rw [norm_thetaHalfTerm]
  exact mul_le_mul_of_nonneg_left (hM z hz) (pow_pos thetaRho_pos _).le

/-- **K2a.** The half product is entire. -/
theorem differentiable_thetaHalfProd : Differentiable ℂ thetaHalfProd := by
  have hT : TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (z : ℂ) => ∏ k ∈ s, (1 + thetaHalfTerm k z)) thetaHalfProd
      Filter.atTop Set.univ := hasProdLocallyUniformlyOn_thetaHalfProd
  have hF : ∀ᶠ s in (Filter.atTop : Filter (Finset ℕ)),
      DifferentiableOn ℂ (fun z : ℂ => ∏ k ∈ s, (1 + thetaHalfTerm k z)) Set.univ := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hd : Differentiable ℂ (fun z : ℂ => ∏ k ∈ s, (1 + thetaHalfTerm k z)) :=
      Differentiable.fun_finsetProd fun k _ =>
        (differentiable_const (1 : ℂ)).add (differentiable_thetaHalfTerm k)
    exact hd.differentiableOn
  exact differentiableOn_univ.mp (hT.differentiableOn hF isOpen_univ)

theorem continuous_thetaHalfProd : Continuous thetaHalfProd :=
  differentiable_thetaHalfProd.continuous

end BLT

end

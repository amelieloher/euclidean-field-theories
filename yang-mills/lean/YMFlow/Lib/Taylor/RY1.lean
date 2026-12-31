module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# YMFlow.Lib.Taylor.RY1

Library subject `Taylor`: declarations used by other proofs and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.LogDetA`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.LogDetA`
section

open Filter Topology

namespace YMFlow.Lib.Taylor
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

section

variable {R : E → Matrix ι ι ℝ}

theorem contDiffAt_det {x : E} {n : WithTop ℕ∞} (hR : ∀ i j, ContDiffAt ℝ n (fun y => R y i j) x) :
    ContDiffAt ℝ n (fun y => (R y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hR _ _)

/-- The derivative of the determinant (Jacobi). -/
theorem fderiv_det {x : E} (hR : ∀ i j, DifferentiableAt ℝ (fun y => R y i j) x) (v : E) :
    fderiv ℝ (fun y => (R y).det) x v = ∑ i, ∑ j, (R x).adjugate i j * fderiv ℝ (fun y => R y j i) x v := by
  have h1 : HasFDerivAt (fun y => (R y).det) (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      ∑ i, (∏ j ∈ Finset.univ.erase i, R x (σ j) j) • fderiv ℝ (fun y => R y (σ i) i) x) x := by
    simp only [Matrix.det_apply']
    refine HasFDerivAt.fun_sum fun σ _ => ?_
    exact (HasFDerivAt.finsetProd fun i _ => (hR (σ i) i).hasFDerivAt).const_mul _
  have h2 : ∀ i, ∑ j, (R x).adjugate i j * fderiv ℝ (fun y => R y j i) x v =
      ((R x).updateCol i fun j => fderiv ℝ (fun y => R y j i) x v).det := fun i => by
    have h := Matrix.cramer_eq_adjugate_mulVec (R x) fun j => fderiv ℝ (fun y => R y j i) x v
    have h3 := congrFun h i
    rw [Matrix.cramer_apply] at h3
    exact h3.symm
  rw [h1.fderiv]
  simp only [h2, Matrix.det_apply', _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Matrix.updateCol_self]
  have h4 : ∏ j ∈ Finset.univ.erase i, (R x).updateCol i (fun j => fderiv ℝ (fun y => R y j i) x v) (σ j) j =
      ∏ j ∈ Finset.univ.erase i, R x (σ j) j :=
    Finset.prod_congr rfl fun j hj => Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)
  rw [h4]; ring

end

variable {R : E → Matrix ι ι ℝ} (hR : ∀ i j, ContDiffAt ℝ 2 (fun y => R y i j) 0) (h1 : R 0 = 1)
include hR h1

theorem det_ev : ∀ᶠ x in 𝓝 (0 : E), (R x).det ≠ 0 ∧ ∀ i j, ContDiffAt ℝ 2 (fun y => R y i j) x := by
  have h2 := (contDiffAt_det hR).continuousAt
  have h3 : ∀ᶠ x in 𝓝 (0 : E), (R x).det ≠ 0 := h2.eventually_ne (by rw [h1, Matrix.det_one]; exact one_ne_zero)
  exact h3.and (eventually_all.2 fun i => eventually_all.2 fun j => (hR i j).eventually (by norm_num))

/-- The derivative of `log|det R|` near `0`. -/
theorem fderiv_logdet (v : E) : (fun x => fderiv ℝ (fun y => Real.log (R y).det) x v) =ᶠ[𝓝 0]
    fun x => ∑ i, ∑ j, (R x)⁻¹ i j * fderiv ℝ (fun y => R y j i) x v := by
  filter_upwards [det_ev hR h1] with x ⟨hx, hd⟩
  have hd' : ∀ i j, DifferentiableAt ℝ (fun y => R y i j) x := fun i j => (hd i j).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun y => (R y).det) x :=
    (contDiffAt_det (n := 2) hd).differentiableAt (by norm_num)
  rw [(h2.hasFDerivAt.log hx).fderiv, _root_.smul_apply, fderiv_det hd', smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]; ring

theorem contDiffAt_logdet : ContDiffAt ℝ 2 (fun y => Real.log (R y).det) 0 :=
  (contDiffAt_det hR).log (by rw [h1, Matrix.det_one]; exact one_ne_zero)

/-- **The first derivative.** -/
theorem logdet_one (v : E) : iteratedFDeriv ℝ 1 (fun y => Real.log (R y).det) 0 ![v] =
    ∑ i, iteratedFDeriv ℝ 1 (fun y => R y i i) 0 ![v] := by
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rw [(fderiv_logdet hR h1 v).eq_of_nhds, h1, inv_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, zero_mul]) (by simp),
    Matrix.one_apply_eq, one_mul]

/-- The entries of the inverse are differentiable, with derivative `-DR` at `0`. -/
theorem inv_deriv (i j : ι) (w : E) : DifferentiableAt ℝ (fun x => (R x)⁻¹ i j) 0 ∧
    fderiv ℝ (fun x => (R x)⁻¹ i j) 0 w = -fderiv ℝ (fun y => R y i j) 0 w := by
  have hdet := contDiffAt_det hR
  have hdet0 : (R 0).det ≠ 0 := by rw [h1, Matrix.det_one]; exact one_ne_zero
  have hP : ∀ i j, DifferentiableAt ℝ (fun x => (R x)⁻¹ i j) 0 := fun i j => by
    have e : (fun x => (R x)⁻¹ i j) = fun x => ((R x).det)⁻¹ * ((R x).updateRow j (Pi.single i 1)).det := by
      funext x
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    rw [e]
    have h2 : ContDiffAt ℝ 2 (fun x => ((R x).updateRow j (Pi.single i 1)).det) 0 := contDiffAt_det fun k l => by
      by_cases hk : k = j
      · subst hk; simp only [Matrix.updateRow_self]; exact contDiffAt_const
      · simp only [Matrix.updateRow_ne hk]; exact hR k l
    exact ((hdet.inv hdet0).mul h2).differentiableAt (by norm_num)
  refine ⟨hP i j, ?_⟩
  have hD : ∀ i j, DifferentiableAt ℝ (fun x => R x i j) 0 := fun i j => (hR i j).differentiableAt (by norm_num)
  have h2 : (fun x => ∑ k, (R x)⁻¹ i k * R x k j) =ᶠ[𝓝 0] fun _ => (1 : Matrix ι ι ℝ) i j := by
    filter_upwards [det_ev hR h1] with x ⟨hx, _⟩
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx)]
  have h3 : HasFDerivAt (fun x => ∑ k, (R x)⁻¹ i k * R x k j) (∑ k, ((R 0)⁻¹ i k • fderiv ℝ (fun x => R x k j) 0 +
      R 0 k j • fderiv ℝ (fun x => (R x)⁻¹ i k) 0)) 0 :=
    HasFDerivAt.fun_sum fun k _ => (hP i k).hasFDerivAt.mul (hD k j).hasFDerivAt
  have h4 := h3.fderiv
  rw [h2.fderiv_eq, fderiv_fun_const] at h4
  have h5 := congrArg (fun Λ : E →L[ℝ] ℝ => Λ w) h4
  simp only [Pi.zero_apply, _root_.zero_apply, _root_.sum_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1, inv_one, Finset.sum_add_distrib] at h5
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Matrix.one_apply_ne hk.symm, zero_mul]) (by simp),
    Finset.sum_eq_single j (fun k _ hk => by rw [Matrix.one_apply_ne hk, zero_mul]) (by simp),
    Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, one_mul] at h5
  linarith

/-- **The second derivative.** -/
theorem logdet_two (v w : E) : iteratedFDeriv ℝ 2 (fun y => Real.log (R y).det) 0 ![v, w] =
    ∑ i, iteratedFDeriv ℝ 2 (fun y => R y i i) 0 ![v, w] -
      ∑ i, ∑ j, iteratedFDeriv ℝ 1 (fun y => R y i j) 0 ![v] * iteratedFDeriv ℝ 1 (fun y => R y j i) 0 ![w] := by
  have hf := contDiffAt_logdet hR h1
  have hd2 : ∀ {F : E → ℝ}, ContDiffAt ℝ 2 F 0 → DifferentiableAt ℝ (fderiv ℝ F) 0 := fun {F} hF =>
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : ∀ {F : E → ℝ}, ContDiffAt ℝ 2 F 0 →
      iteratedFDeriv ℝ 2 F 0 ![v, w] = fderiv ℝ (fun x => fderiv ℝ F x w) 0 v := fun {F} hF => by
    rw [iteratedFDeriv_two_apply]
    have h := (hd2 hF).hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : E))
    rw [h.fderiv]; simp
  have hw : ∀ i j, DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => R y i j) x w) 0 := fun i j =>
    (hd2 (hR i j)).clm_apply (differentiableAt_const w)
  have h3 : HasFDerivAt (fun x => ∑ i, ∑ j, (R x)⁻¹ i j * fderiv ℝ (fun y => R y j i) x w)
      (∑ i, ∑ j, ((R 0)⁻¹ i j • fderiv ℝ (fun x => fderiv ℝ (fun y => R y j i) x w) 0 +
        fderiv ℝ (fun y => R y j i) 0 w • fderiv ℝ (fun x => (R x)⁻¹ i j) 0)) 0 :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      (inv_deriv hR h1 i j w).1.hasFDerivAt.mul (hw j i).hasFDerivAt
  rw [h2 hf, (fderiv_logdet hR h1 w).fderiv_eq, h3.fderiv]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    h1, inv_one, (inv_deriv hR h1 _ _ v).2, Finset.sum_add_distrib, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, zero_mul]) (by simp),
      Matrix.one_apply_eq, one_mul, h2 (hR i i)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

end YMFlow.Lib.Taylor

end

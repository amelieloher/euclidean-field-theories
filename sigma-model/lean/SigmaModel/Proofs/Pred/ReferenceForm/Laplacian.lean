module

public import SigmaModel.Proofs.Pred.ReferenceForm.Fold

/-! CutReferenceLaplacian, P2:L4455–4458. -/

public section

open scoped Matrix
open SigmaModel.Pred SigmaModel.Compact

namespace SigmaModel.PredReference

private theorem shift_mulVec {G : Type*} [Fintype G] [AddCommGroup G]
    (K : Matrix G G ℝ) (hK : ∀ x y s, K (x+s) (y+s) = K x y)
    (f : G → ℝ) (x s : G) :
    (K *ᵥ fun y => f (y+s)) x = (K *ᵥ f) (x+s) := by
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun y => ?_
  change K x y * f (y+s) = K (x+s) (y+s) * f (y+s)
  rw [hK]

private theorem diff_mulVec {R : ℕ} [NeZero R] (f : Site R R → ℝ) (e : Bond R) :
    (diffMatrix R *ᵥ f) e = f e.tip - f e.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, diffMatrix, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The cross energy of a translation-invariant positive form with the torus
Laplacian is nonnegative. -/
theorem laplace_cross_nonneg {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : ∀ x y s, D (x+s) (y+s) = D x y)
    (hp : ∀ f, 0 ≤ quadratic D f) (f : Site R R → ℝ) :
    0 ≤ (D *ᵥ f) ⬝ᵥ (planeFold R (convKer laplaceForm) *ᵥ f) := by
  classical
  let g (i : Fin 2) (x : Site R R) := f (x + step R R i) - f x
  have hg (i : Fin 2) (x : Site R R) :
      (D *ᵥ g i) x = (D *ᵥ f) (x + step R R i) - (D *ᵥ f) x := by
    change (D *ᵥ ((fun y => f (y + step R R i)) - f)) x = _
    rw [Matrix.mulVec_sub, Pi.sub_apply, shift_mulVec D hD]
  rw [planeFold, ObsFold.fold_laplace, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, diff_mulVec, Bond.tip, ← hg]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_nonneg fun i _ => ?_
  have he : (∑ x, g i x * (D *ᵥ g i) x) = quadratic D (g i) := by
    simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  change 0 ≤ ∑ x, g i x * (D *ᵥ g i) x
  rw [he]
  exact hp (g i)

end SigmaModel.PredReference

namespace SigmaModel

open PredReference

private theorem folded_translate {R : ℕ} [NeZero R] (κ : Lattice → ℝ)
    (x y s : Site R R) :
    planeFold R (convKer κ) (x+s) (y+s) = planeFold R (convKer κ) x y := by
  simp only [planeFold, LiftChartBounds.fold_conv_displacement]
  exact congrArg (fun d : Site R R =>
    ∑' z : {z : Lattice // (Periods.square R R).proj z = d}, κ z.val)
    (add_sub_add_right_eq_sub y x s)

theorem CutReferenceLaplacian.proof : CutReferenceLaplacian.Stmt := by
  intro c B rate hc hB hr κ hκ R _ hR f
  obtain ⟨_, _, H⟩ := CutReferenceFold.proof rate hr
  have hlo := (H c B hc hB κ hκ R hR).2.2.2
  let K := planeFold R (convKer κ)
  let J := planeFold R (convKer laplaceForm)
  let D := K - c • J
  have hD (x y s : Site R R) : D (x+s) (y+s) = D x y := by
    simp only [D, K, J, Matrix.sub_apply, Matrix.smul_apply, folded_translate]
  have hp (u : Site R R → ℝ) : 0 ≤ quadratic D u := by
    have h := (hlo u).1
    rw [← torusLaplace_energy] at h
    have he : quadratic D u = quadratic K u - c * quadratic J u := by
      simp only [D, quadratic, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
        sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [he]
    exact sub_nonneg.mpr h
  have hcross := laplace_cross_nonneg D hD hp f
  have hcross' : 0 ≤ ∑ x, ((K *ᵥ f) x - c * (J *ᵥ f) x) * (J *ᵥ f) x := by
    simpa only [D, J, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct] using hcross
  have he : (∑ x, ((K *ᵥ f) x)^2) - c^2 * (∑ x, ((J *ᵥ f) x)^2) =
      (∑ x, ((K *ᵥ f) x - c * (J *ᵥ f) x)^2) +
      2*c * ∑ x, ((K *ᵥ f) x - c * (J *ᵥ f) x) * (J *ᵥ f) x := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  apply sub_nonneg.mp
  rw [he]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by positivity) hcross')

end SigmaModel

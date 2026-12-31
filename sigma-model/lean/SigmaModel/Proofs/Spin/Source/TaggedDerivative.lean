module

public import SigmaModel.Proofs.Spin.Source.PolynomialSlots
public import SigmaModel.Proofs.Spin.Source.Insertion

/-!
# Polynomial direction derivatives as tagged insertions
L3472–L3489. Differentiation at fixed centred Gaussian coordinates
inserts the deterministic translated direction in one slot. The
actual Fréchet derivative is the finite sum of these tagged terms.
-/

public section

namespace SigmaModel.SpinSource

/-- The directional derivative of the ordered polynomial is the sum of
the ordered monomials with one leg replaced. -/
theorem wickEval_directional {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (z h : I → ℝ) :
    fderiv ℝ (spinWickEval A) z h =
      ∑ k : Fin m, ∑ v, A v * ∏ i, if i = k then h (v i) else z (v i) := by
  classical
  have hdiff : DifferentiableAt ℝ (spinWickEval A) z := by
    unfold spinWickEval
    fun_prop
  have hline : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  have H := hdiff.hasFDerivAt
  have hzero : z + (0 : ℝ) • h = z := by simp
  rw [← hzero] at H
  have hder := H.comp_hasDerivAt 0 hline
  rw [hzero] at hder
  rw [hder.unique (wickEval_affine_derivative A z h)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => if i = k then h (v i) else z (v i)) (Finset.mem_univ k)]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

end SigmaModel.SpinSource

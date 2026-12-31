module

public import Phi44.Proofs.P1.OU.CorrectorBilinear

/-!
# Multiplication by a site phase in the vector resolvent

Moving a phase from the second argument of the one-form energy to its
first argument leaves a commutator supported on neighboring sites.
-/

open Filter MeasureTheory
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}

/-- The commutator of the spin Hessian with multiplication by a site phase. -/
@[expose] public def ouCorrectorPhaseError (c : TorusSite L → ℂ)
    (v : TorusField L → TorusSite L → ℂ) (φ : TorusField L) (x : TorusSite L) : ℂ :=
  ∑ k, ((c x - c (x + unitSite k)) * v φ (x + unitSite k) +
    (c x - c (x - unitSite k)) * v φ (x - unitSite k))

private theorem ou_phase_hessian_row (mass g : ℝ) (c v : TorusSite L → ℂ)
    (φ : TorusField L) (x : TorusSite L) :
    ∑ y, (gibbsHessian L mass g φ x y : ℂ) * ((c y - c x) * v y) =
      ∑ k, ((c x - c (x + unitSite k)) * v (x + unitSite k) +
        (c x - c (x - unitSite k)) * v (x - unitSite k)) := by
  classical
  have he (y : TorusSite L) :
      (gibbsHessian L mass g φ x y : ℂ) * ((c y - c x) * v y) =
        ∑ k, ((if y = x + unitSite k then 1 else 0) * ((c x - c y) * v y) +
          (if y = x - unitSite k then 1 else 0) * ((c x - c y) * v y)) := by
    by_cases h : y = x
    · subst y
      simp only [sub_self, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    · have h' : x ≠ y := Ne.symm h
      simp only [gibbsHessian, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_ne _ h',
        add_zero, laplacian, Matrix.of_apply, ite_eq_right h, sub_zero, Complex.ofReal_neg,
        Complex.ofReal_sum, Complex.ofReal_add,
        neg_mul, Finset.sum_mul, add_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> push_cast <;> ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Moving phase multiplication through the weak form leaves the
nearest-neighbor commutator. -/
public theorem ou_corrector_form_phase (mass g : ℝ)
    {z v : TorusField L → TorusSite L → ℂ}
    {Z V : TorusSite L → TorusField L → TorusSite L → ℂ}
    (c : TorusSite L → ℂ) (hz : HVecDomain μ z Z) (hv : HVecDomain μ v V)
    (hzc : HVecDomain μ (fun φ x => conj (c x) * z φ x) (fun x φ y => conj (c x) * Z x φ y))
    (hvc : HVecDomain μ (fun φ x => c x * v φ x) (fun x φ y => c x * V x φ y)) :
    hForm μ mass g z Z (fun φ x => c x * v φ x) (fun x φ y => c x * V x φ y) -
      hForm μ mass g (fun φ x => conj (c x) * z φ x) (fun x φ y => conj (c x) * Z x φ y) v V =
        l2InnerField μ z (ouCorrectorPhaseError c v) := by
  have heGrad (x : TorusSite L) :
      l2InnerField μ (Z x) (fun φ y => c x * V x φ y) =
        l2InnerField μ (fun φ y => conj (c x) * Z x φ y) (V x) := by
    unfold l2InnerField
    simp only [map_mul, Complex.conj_conj]
    congr 1
    funext φ
    exact Finset.sum_congr rfl fun _ _ => by ring
  have heHess (φ : TorusField L) :
      (∑ x, ∑ y, conj (z φ x) * (gibbsHessian L mass g φ x y : ℂ) * (c y * v φ y)) -
        (∑ x, ∑ y, conj (conj (c x) * z φ x) * (gibbsHessian L mass g φ x y : ℂ) * v φ y) =
      ∑ x, conj (z φ x) * ouCorrectorPhaseError c v φ x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib, ouCorrectorPhaseError, ← ou_phase_hessian_row mass g c (v φ) φ x,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [map_mul, Complex.conj_conj]
      ring
  unfold hForm
  simp_rw [heGrad]
  rw [add_sub_add_left_eq_sub]
  rw [← integral_sub (ou_integrable_hessian mass g hz hvc) (ou_integrable_hessian mass g hzc hv)]
  simp_rw [heHess]
  rfl

/-- Site multiplication can be moved to the first argument of the unweighted
pairing by conjugating its coefficient. -/
public theorem ou_l2InnerField_phase (c : TorusSite L → ℂ)
    (z v : TorusField L → TorusSite L → ℂ) :
    l2InnerField μ z (fun φ x => c x * v φ x) =
      l2InnerField μ (fun φ x => conj (c x) * z φ x) v := by
  unfold l2InnerField
  simp only [map_mul, Complex.conj_conj]
  congr 1
  funext φ
  exact Finset.sum_congr rfl fun _ _ => by ring

end Phi44.Proofs

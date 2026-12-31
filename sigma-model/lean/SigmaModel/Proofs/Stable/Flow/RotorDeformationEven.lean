module

public import SigmaModel.Statements.Stable.Flow

/-!
# Evenness of the rotor deformation

Proves `RotorDeformationEven.Stmt`. The initial product at L6395 and the
second-order deformation at L6418 give the parity asserted at L6401 and L6491.
-/

public section

open MvPolynomial

namespace SigmaModel

namespace RotorDeformationEven

private noncomputable def reverseField (σ : Type*) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval fun j => -X j

private theorem reverseField_X {σ : Type*} (j : σ) : reverseField σ (X j) = -X j :=
  aeval_X _ _

private theorem reverseField_pderiv {σ : Type*} (i : σ) (q : MvPolynomial σ ℝ) :
    reverseField σ (pderiv i q) = -pderiv i (reverseField σ q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c => simp [reverseField]
  | add q r hq hr =>
    simp only [map_add, hq, hr, neg_add]
  | mul_X q j hq =>
    have hX : reverseField σ (pderiv i (X j)) = pderiv i (X j) := by
      by_cases h : j = i <;> simp [pderiv_X, h]
    simp only [pderiv_mul, map_add, map_mul, reverseField_X, hq, hX, map_neg,
      neg_mul, mul_neg, neg_neg, neg_add]

private theorem semiconj_partial {V : Type*} {d : ℕ} (i : V × Fin (d + 1)) :
    SemiconjBy (reverseField (V × Fin (d + 1))).toLinearMap
      (rotorPartial i) (-rotorPartial i) := by
  apply LinearMap.ext
  exact reverseField_pderiv i

private theorem semiconj_axis {V : Type*} [Fintype V] (d : ℕ) :
    SemiconjBy (reverseField (V × Fin (d + 1))).toLinearMap
      (rotorAxisDeriv d) (-rotorAxisDeriv d) := by
  apply LinearMap.ext
  intro q
  simp only [Module.End.mul_apply, LinearMap.neg_apply, rotorAxisDeriv, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_sum]
  change (∑ i : V, reverseField _ (pderiv (i, (0 : Fin (d + 1))) q)) =
    -∑ i : V, pderiv (i, (0 : Fin (d + 1))) (reverseField _ q)
  simp only [reverseField_pderiv, Finset.sum_neg_distrib]

private theorem commute_second_order {R : Type*} [Ring R] {r A B : R}
    (hA : SemiconjBy r A (-A)) (hB : SemiconjBy r B (-B)) : Commute r (A * B) := by
  have h := (hA.mul_right hB).eq
  rw [neg_mul_neg] at h
  exact h

private theorem commute_bondDeriv {V : Type*} (d : ℕ) (i j : V) :
    Commute (reverseField (V × Fin (d + 1))).toLinearMap (rotorBondDeriv d i j) := by
  rw [rotorBondDeriv]
  refine (commute_second_order (semiconj_partial (i, 0)) (semiconj_partial (j, 0))).sub_right ?_
  exact Commute.sum_right _ _ _ fun a _ =>
    commute_second_order (semiconj_partial (i, a.succ)) (semiconj_partial (j, a.succ))

private theorem commute_deformationOp {V : Type*} [Fintype V] (g : SpinGraph V) (d : ℕ)
    (δ t : ℝ) :
    Commute (reverseField (V × Fin (d + 1))).toLinearMap (g.deformationOp d δ t) := by
  rw [SpinGraph.deformationOp]
  apply Commute.add_right
  · apply Commute.smul_right
    rw [pow_two]
    exact commute_second_order (semiconj_axis d) (semiconj_axis d)
  · apply Commute.smul_right
    rw [SpinGraph.bondOp]
    exact Commute.sum_right _ _ _ fun e _ => (commute_bondDeriv d e.1 e.2).smul_right _

private theorem reverseField_product {V : Type*} [Fintype V] {d : ℕ} (N : V → ℕ) :
    reverseField (V × Fin (d + 1)) (rotorProduct N) = rotorProduct N := by
  rw [rotorProduct, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [rotorSiteFactor, ← Polynomial.aeval_algHom_apply]
  congr 1
  simp [lorentzSquare, lorentzPair, reverseField_X]

private theorem reverseField_deformation {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (N : V → ℕ) (δ t : ℝ) :
    reverseField (V × Fin (d + 1)) (g.deformation N δ t) = g.deformation N δ t := by
  rw [SpinGraph.deformation, rotorExpNeg, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  have h := LinearMap.congr_fun ((commute_deformationOp g d δ t).pow_right k).eq
    (rotorProduct N)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, reverseField_product] at h
  rw [h]

end RotorDeformationEven

theorem RotorDeformationEven.proof : RotorDeformationEven.Stmt := by
  intro d V _ g N δ t z
  have hEval : aeval (-z) = (aeval z).comp (RotorDeformationEven.reverseField _) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [aeval_X, AlgHom.comp_apply, RotorDeformationEven.reverseField_X, map_neg]
    rfl
  rw [hEval, AlgHom.comp_apply, RotorDeformationEven.reverseField_deformation]

end SigmaModel

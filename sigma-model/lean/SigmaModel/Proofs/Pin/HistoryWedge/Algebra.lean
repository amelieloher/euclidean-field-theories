module

public import SigmaModel.Defs.Pin.History

/-! Finite coefficient algebra for the history wedge (L4328–L4368). -/

public section

open scoped Matrix
open Finset
namespace SigmaModel.PinHistoryWedge

noncomputable section

open Classical in
theorem basis_apply {I : Type*} (a b : I) :
    pinBasis a b = if b = a then 1 else 0 := by
  classical
  simp [pinBasis, Pi.single_apply]

theorem mulVec_basis {I K : Type*} [Fintype I] (P : Matrix K I ℝ) (a : I) (x : K) :
    (P *ᵥ pinBasis a) x = P x a := by
  classical
  simp [Matrix.mulVec, dotProduct, basis_apply]

theorem tensor_entry {I K : Type*} [Fintype I] (P : Matrix K I ℝ)
    (C : Matrix I I ℝ) (x y : K) :
    liftTensor P C x y = ∑ a, ∑ b, C a b * P x a * P y b := by
  simp only [liftTensor, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem alternating_swap {I : Type*} [Fintype I] (C : Matrix I I ℝ)
    (hC : PinAlternating C) (f : I → I → ℝ) :
    (∑ a, ∑ b, C a b * f b a) = -(∑ a, ∑ b, C a b * f a b) := by
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  rw [hC b a]
  ring

theorem generator_basis_sum {G : Type*} [Fintype G] {n : ℕ}
    (A : LiftLabel G n → ℝ) (x : G) :
    liftGenerator A x = ∑ a, A a • liftGenerator (pinBasis a) x := by
  classical
  simp only [liftGenerator, smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  rw [sum_eq_single (x, τ)]
  · simp [basis_apply]
  · intro a _ ha
    rw [basis_apply, ite_eq_right (Ne.symm ha), smul_smul, mul_zero]
    exact zero_smul ℝ (Bg.planeGenerator τ)
  · simp

theorem comm_expand {G : Type*} [Fintype G] {n : ℕ}
    (A B : LiftLabel G n → ℝ) (x : LiftLabel G n) :
    pinComm A B x = ∑ a, ∑ b, A a * B b * pinComm (pinBasis a) (pinBasis b) x := by
  let coord : (Amb n →L[ℝ] Amb n) →ₗ[ℝ] ℝ :=
    { toFun := liftPlaneCoord x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change coord (liftGenerator A x.1 * liftGenerator B x.1 -
    liftGenerator B x.1 * liftGenerator A x.1) = _
  rw [generator_basis_sum A, generator_basis_sum B]
  have hs (r s : ℝ) (M N : Amb n →L[ℝ] Amb n) :
      (r • M) * (s • N) = (r * s) • (M * N) := by
    ext v
    simp [smul_smul, mul_comm]
  simp only [sum_mul, mul_sum, hs]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun b a => (A a * B b) •
      (liftGenerator (pinBasis a) x.1 * liftGenerator (pinBasis b) x.1))]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change _ = A a * B b * coord
    (liftGenerator (pinBasis a) x.1 * liftGenerator (pinBasis b) x.1 -
    liftGenerator (pinBasis b) x.1 * liftGenerator (pinBasis a) x.1)
  rw [map_sub]
  ring

end

end SigmaModel.PinHistoryWedge

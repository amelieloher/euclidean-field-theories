module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Pin.HistoryWedge.HistoryCalculus
public import SigmaModel.Proofs.Pin.Transport.Projection

/-! Finite sum algebra for PinHistoryPrimitive, L4685–L4693. -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryPrimitive

noncomputable section

theorem div_sum {G I : Type*} [Fintype G] [Fintype I] {n : ℕ}
    (D : Config G n → ℝ)
    (C : I → Config G n → Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (hs : ∀ i a b, PinSmooth (fun r => C i r a b)) (q : Config G n) :
    pinDiv D (fun r => ∑ i, C i r) q = ∑ i, pinDiv D (C i) q := by
  classical
  funext a
  simp only [pinDiv, liftDiv, Matrix.sum_apply, Finset.sum_apply]
  simp_rw [PinHistoryWedge.basisDeriv_sum _ _ (fun i => hs i _ _)]
  simp only [sum_mul, ← sum_sub_distrib, sum_add_distrib, sum_div]
  congr 1
  · rw [sum_comm]
  · calc
      _ = ∑ x : LiftLabel G n, ∑ i : I, ∑ y : LiftLabel G n,
          C i q x y * pinComm (pinBasis x) (pinBasis y) a / 2 := by
        apply sum_congr rfl
        intro x _
        exact sum_comm
      _ = _ := sum_comm

theorem bracket_sum {G H I : Type} [Fintype G] [Fintype H] [Fintype I] {n : ℕ}
    (U : LiftKernel G H n) (C : I → Matrix (LiftLabel H n) (LiftLabel H n) ℝ)
    (q : Config G n) (V : Config H n) :
    pinBracketTwo U (∑ i, C i) q V = ∑ i, pinBracketTwo U (C i) q V := by
  funext a
  simp only [pinBracketTwo, Matrix.sum_apply, Finset.sum_apply, sum_mul, sum_div]
  calc
    _ = ∑ b : LiftLabel H n, ∑ i : I, ∑ c : LiftLabel H n,
        C i b c * pinBracket U (pinBasis b) (pinBasis c) q V a / 2 := by
      apply sum_congr rfl
      intro b _
      exact sum_comm
    _ = _ := sum_comm

theorem tensor_sum {G H I : Type*} [Fintype H] [Fintype I]
    (P : Matrix G H ℝ) (C : I → Matrix H H ℝ) :
    liftTensor P (∑ i, C i) = ∑ i, liftTensor P (C i) := by
  classical
  simp only [liftTensor, Matrix.mul_sum, Matrix.sum_mul]

theorem field_sum {n L J : ℕ} [NeZero L] {X : TorusChain}
    {I : Type*} [Fintype I] (D : ℕ → LiftStepData n L) (i : ℕ)
    (A : I → LiftLabel (X.Grp i) n → ℝ) (q : X.LocHistory J n) :
    X.pinField D i (∑ j, A j) q = ∑ j, X.pinField D i (A j) q := by
  funext a
  simp only [TorusChain.pinField, Matrix.mulVec_sum, Finset.sum_apply]

theorem field_zero {n L J : ℕ} [NeZero L] {X : TorusChain}
    (D : ℕ → LiftStepData n L) (i : ℕ) (q : X.LocHistory J n) :
    X.pinField D i 0 q = 0 := by
  funext a
  simp [TorusChain.pinField]

theorem one_linear {G : Type*} {n : ℕ} (q : Config G n) :
    ∃ f : (LiftLabel G n → ℝ) →ₗ[ℝ] (FormCalc.Idx G n 1 → ℝ),
      ∀ A, f A = pinOne A q := by
  let f : (LiftLabel G n → ℝ) →ₗ[ℝ] (FormCalc.Idx G n 1 → ℝ) :=
    { toFun := fun A => pinOne A q
      map_add' := by
        intro A B
        funext I
        simp [pinOne, FormCalc.oneArr, liftGenerator, add_smul, sum_add_distrib]
      map_smul' := by
        intro c A
        funext I
        simp [pinOne, FormCalc.oneArr, liftGenerator, mul_smul, mul_sum] }
  exact ⟨f, fun _ => rfl⟩

end

end SigmaModel.PinHistoryPrimitive

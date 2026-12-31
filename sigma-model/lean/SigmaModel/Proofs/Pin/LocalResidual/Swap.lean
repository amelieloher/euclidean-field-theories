module

public import SigmaModel.Statements.Pin.Local
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Antisymmetry in the ordered outgoing source pair in L4402 and L4543. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Bg

private theorem comm_swap {G : Type} {n : ℕ} (A B : LiftLabel G n → ℝ) :
    pinComm B A = -pinComm A B := by
  funext a
  unfold pinComm liftPlaneCoord spinMatrix
  simp [sub_eq_add_neg]

private theorem bracket_swap {G H : Type} [Fintype G] [Fintype H] {n : ℕ}
    (U : LiftKernel G H n) (A B : LiftLabel H n → ℝ) (q : Config G n) (V : Config H n) :
    pinBracket U B A q V = -pinBracket U A B q V := by
  funext a
  unfold pinBracket
  rw [comm_swap A B, comm_swap (U q V *ᵥ A) (U q V *ᵥ B), Matrix.mulVec_neg]
  simp only [Pi.neg_apply]
  ring

private theorem source_swap {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (a b : LiftLabel ((liftAux L D.strength).Grp 1) n) :
    D.pinChartSource V (.inr (b,a)) = -D.pinChartSource V (.inr (a,b)) := by
  funext z j
  simp only [LiftStepData.pinChartSource, pinSource, Pi.neg_apply]
  rw [bracket_swap]
  simp [liftGenerator, spinProj, smul_neg]
  ring

private theorem gaussianG1_neg {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (f : (I → ℝ) → I → ℝ) (z : I → ℝ) (i j : I) :
    gaussianG1 P m (-f) z i j = -gaussianG1 P m f z i j := by
  have hw (u v : I → ℝ) :
      wedgeCoeffs u (-v) i j = -wedgeCoeffs u v i j := by
    simp [wedgeCoeffs]
    ring
  unfold gaussianG1
  simp only [Pi.neg_apply, hw, MeasureTheory.integral_neg, mul_neg]

theorem liftInverseVector_neg {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (f : (I → ℝ) → I → ℝ) (J : ℕ) (z : I → ℝ) (i j : I) :
    liftInverseVector P m W (-f) J z i j = -liftInverseVector P m W f J z i j := by
  let T := liftInverseVectorStep P m W
  have hs (g : (I → ℝ) → I → ℝ) : T (-g) = -T g := by
    funext z j
    simp only [T, liftInverseVectorStep, gaussianG1_neg, mul_neg,
      Finset.sum_neg_distrib, neg_neg, Pi.neg_apply]
  have hi (l : ℕ) : T^[l] (-f) = -(T^[l] f) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hs]
  unfold liftInverseVector
  change ∑ l ∈ Finset.range (J+1), gaussianG1 P m (T^[l] (-f)) z i j = _
  simp only [hi, gaussianG1_neg, Finset.sum_neg_distrib, T]

private theorem uncut_swap {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (a b : LiftLabel ((liftAux L D.strength).Grp 1) n) :
    D.pinUncutTensor order q V (.inr (b,a)) = - D.pinUncutTensor order q V (.inr (a,b)) := by
  have hinv (z : D.InputCoord → ℝ) :
      D.pinChartInverse order V (.inr (b,a)) z = -D.pinChartInverse order V (.inr (a,b)) z := by
    ext i j
    unfold LiftStepData.pinChartInverse
    rw [source_swap]
    simp only [Matrix.of_apply, Matrix.neg_apply, liftInverseVector_neg]
  dsimp only [LiftStepData.pinUncutTensor, liftTensor]
  rw [hinv, Matrix.mul_neg, Matrix.neg_mul]

theorem local_swap {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) (a b : LiftLabel (X.Grp (i+1)) n) :
    D.pinLocalTensor order X i q V (.inr (b,a)) = -D.pinLocalTensor order X i q V (.inr (a,b)) := by
  classical
  ext x y
  unfold LiftStepData.pinLocalTensor
  simp only [Matrix.of_apply, Matrix.neg_apply]
  split
  · simp
  · rw [Finset.sum_comm, ← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> (first
      | solve | exfalso; tauto
      | solve | rw [uncut_swap, Matrix.neg_apply]
      | simp)

end SigmaModel.PinLocalResidual

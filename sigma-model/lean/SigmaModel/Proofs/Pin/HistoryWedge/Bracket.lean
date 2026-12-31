module

public import SigmaModel.Proofs.Pin.HistoryWedge.HistoryCalculus

/-! Bilinearity of the one-step bracket correction (L4350–L4366). -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryWedge

noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

private theorem along_expand (U : LiftKernel G H n) (A B : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) (y : LiftLabel G n)
    (hL : ∀ a b, PinSmooth (fun r => U r V a b))
    (hR : ∀ a b, PinSmooth (fun r => U q r a b)) :
    liftAlong U A (fun r W => (U r W *ᵥ B) y) q V =
      ∑ a, ∑ b, A a * B b *
        liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) y) q V := by
  classical
  unfold liftAlong
  have hdL (x : LiftLabel G n) :
      liftBasisDeriv x (fun r => (U r V *ᵥ B) y) q =
        ∑ b, liftBasisDeriv x (fun r => U r V y b) q * B b := by
    unfold Matrix.mulVec dotProduct
    rw [basisDeriv_sum x q (fun b => smooth_mul (hL y b) (smooth_const (B b)))]
    apply sum_congr rfl
    intro b _
    rw [basisDeriv_mul x q (hL y b) (smooth_const (B b)), basisDeriv_const, mul_zero, add_zero]
  have hdR (x : LiftLabel H n) :
      liftBasisDeriv x (fun r => (U q r *ᵥ B) y) V =
        ∑ b, liftBasisDeriv x (fun r => U q r y b) V * B b := by
    unfold Matrix.mulVec dotProduct
    rw [basisDeriv_sum x V (fun b => smooth_mul (hR y b) (smooth_const (B b)))]
    apply sum_congr rfl
    intro b _
    rw [basisDeriv_mul x V (hR y b) (smooth_const (B b)), basisDeriv_const, mul_zero, add_zero]
  simp_rw [mulVec_basis, hdL, hdR]
  have hsingle (a b : LiftLabel H n) :
      (∑ x, pinBasis a x * liftBasisDeriv x (fun r => U q r y b) V) =
        liftBasisDeriv a (fun r => U q r y b) V := by
    simp [basis_apply]
  simp_rw [hsingle]
  simp only [Matrix.mulVec, dotProduct, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  · calc
      _ = ∑ x, ∑ a, ∑ b, U q V x a * A a *
          (liftBasisDeriv x (fun r => U r V y b) q * B b) := by
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
      _ = ∑ a, ∑ x, ∑ b, U q V x a * A a *
          (liftBasisDeriv x (fun r => U r V y b) q * B b) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro x _
        ring
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring

omit [Fintype G] in
private theorem mulVec_comm (P : Matrix (LiftLabel G n) (LiftLabel H n) ℝ)
    (A B : LiftLabel H n → ℝ) (y : LiftLabel G n) :
    (P *ᵥ pinComm A B) y =
      ∑ a, ∑ b, A a * B b * (P *ᵥ pinComm (pinBasis a) (pinBasis b)) y := by
  unfold Matrix.mulVec dotProduct
  simp_rw [comm_expand A B]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  ring

private theorem comm_mulVec (P : Matrix (LiftLabel G n) (LiftLabel H n) ℝ)
    (A B : LiftLabel H n → ℝ) (y : LiftLabel G n) :
    pinComm (P *ᵥ A) (P *ᵥ B) y =
      ∑ a, ∑ b, A a * B b * pinComm (P *ᵥ pinBasis a) (P *ᵥ pinBasis b) y := by
  rw [comm_expand]
  have hb (a : LiftLabel H n) : P *ᵥ pinBasis a = fun x => P x a :=
    funext (mulVec_basis P a)
  simp_rw [hb, comm_expand (fun x => P x _) (fun x => P x _)]
  simp only [Matrix.mulVec, dotProduct, mul_sum, sum_mul]
  calc
    _ = ∑ x, ∑ a, ∑ z, ∑ b, P x a * A a * (P z b * B b) *
        pinComm (pinBasis x) (pinBasis z) y := by
      apply sum_congr rfl
      intro x _
      calc
        _ = ∑ z, ∑ a, ∑ b, P x a * A a * (P z b * B b) *
            pinComm (pinBasis x) (pinBasis z) y := by
          apply sum_congr rfl
          intro z _
          rw [sum_comm]
        _ = _ := sum_comm
    _ = ∑ a, ∑ x, ∑ z, ∑ b, P x a * A a * (P z b * B b) *
        pinComm (pinBasis x) (pinBasis z) y := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      calc
        _ = ∑ x, ∑ b, ∑ z, P x a * A a * (P z b * B b) *
            pinComm (pinBasis x) (pinBasis z) y := by
          apply sum_congr rfl
          intro x _
          rw [sum_comm]
        _ = ∑ b, ∑ x, ∑ z, P x a * A a * (P z b * B b) *
            pinComm (pinBasis x) (pinBasis z) y := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro b _
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro z _
          ring

theorem bracket_expand (U : LiftKernel G H n) (A B : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) (y : LiftLabel G n)
    (hL : ∀ a b, PinSmooth (fun r => U r V a b))
    (hR : ∀ a b, PinSmooth (fun r => U q r a b)) :
    pinBracket U A B q V y =
      ∑ a, ∑ b, A a * B b * pinBracket U (pinBasis a) (pinBasis b) q V y := by
  unfold pinBracket
  rw [mulVec_comm, comm_mulVec, along_expand U A B q V y hL hR,
    along_expand U B A q V y hL hR]
  rw [sum_comm (f := fun b a => B b * A a *
    liftAlong U (pinBasis b) (fun r W => (U r W *ᵥ pinBasis a) y) q V)]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem bracket_push {I : Type*} [Fintype I] (U : LiftKernel G H n)
    (P : Matrix (LiftLabel H n) I ℝ) (C : Matrix I I ℝ)
    (q : Config G n) (V : Config H n) (y : LiftLabel G n)
    (hL : ∀ a b, PinSmooth (fun r => U r V a b))
    (hR : ∀ a b, PinSmooth (fun r => U q r a b)) :
    (∑ a, ∑ b, C a b * pinBracket U (fun x => P x a) (fun x => P x b) q V y) / 2 =
      pinBracketTwo U (liftTensor P C) q V y := by
  unfold pinBracketTwo
  congr 1
  have he (a b : I) := bracket_expand U (fun x => P x a) (fun x => P x b) q V y hL hR
  simp_rw [he, tensor_entry]
  simp only [mul_sum, sum_mul]
  calc
    _ = ∑ a, ∑ x, ∑ b, ∑ z, C a b *
        (P x a * P z b * pinBracket U (pinBasis x) (pinBasis z) q V y) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ x, ∑ a, ∑ b, ∑ z, C a b *
        (P x a * P z b * pinBracket U (pinBasis x) (pinBasis z) q V y) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      calc
        _ = ∑ a, ∑ z, ∑ b, C a b *
            (P x a * P z b * pinBracket U (pinBasis x) (pinBasis z) q V y) := by
          apply sum_congr rfl
          intro a _
          rw [sum_comm]
        _ = ∑ z, ∑ a, ∑ b, C a b *
            (P x a * P z b * pinBracket U (pinBasis x) (pinBasis z) q V y) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro z _
          apply sum_congr rfl
          intro a _
          apply sum_congr rfl
          intro b _
          ring

end

end SigmaModel.PinHistoryWedge


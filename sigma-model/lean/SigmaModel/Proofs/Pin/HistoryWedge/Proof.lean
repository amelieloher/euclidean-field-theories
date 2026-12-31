module

public import SigmaModel.Proofs.Pin.HistoryWedge.HistoryBracket
public import SigmaModel.Proofs.Pin.Descent.Proof

/-! PinHistoryWedge, e.pin.wedge, L4362–L4368. -/

public section

open scoped Matrix
open Finset Classical

namespace SigmaModel

namespace PinHistoryWedge

noncomputable section

variable {X : TorusChain} {n L J : ℕ} [NeZero L]

private theorem level_div_split (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (i : Fin (J + 1)) (C : X.LocHistory J n →
      Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ) (q : X.LocHistory J n)
    (y : LiftLabel (X.Grp i) n) :
    (X.pinLevelDiv g b β i C q + pinInsert (X.pinTotalScore D g b β i q) (C q)) y =
      (∑ a, (C q a y *
        (liftBasisDeriv a (X.pinLevelAction g b β i q) (q i) +
          X.pinTotalScore D g b β i q a) -
        liftBasisDeriv a (fun v => C (Function.update q i v) a y) (q i))) +
      (∑ a, ∑ c, C q a c * pinComm (pinBasis a) (pinBasis c) y) / 2 := by
  classical
  simp only [TorusChain.pinLevelDiv, pinDiv, liftDiv,
    Pi.add_apply, pinInsert]
  have he : Function.update q i (q i) = q := Function.update_eq_self i q
  rw [he]
  simp only [mul_add, add_sub_assoc, sum_add_distrib, sum_sub_distrib]
  have h : (∑ a, X.pinTotalScore D g b β i q a * C q a y) =
      ∑ a, C q a y * X.pinTotalScore D g b β i q a := by
    apply sum_congr rfl
    intro a _
    ring
  rw [h]
  ring

private theorem first_term (D : ℕ → LiftStepData n L)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin (J + 1))
    (C : X.LocHistory J n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (hf : X.IsLocFuture i.val C) (hs : ∀ a c, PinSmooth (fun r => C (X.pinHistory r) a c))
    (q : X.LocHistory J n) (y : LiftLabel (X.PinSite J) n)
    (hd : ∀ a, liftDiv (X.pinHistoryAction g b β)
      (fun r => X.pinField D i (pinBasis a) (X.pinHistory r)) (X.pinConfig q) =
        liftBasisDeriv a (X.pinLevelAction g b β i q) (q i) +
          X.pinTotalScore D g b β i q a) :
    (∑ a, ∑ c, (C q a c * liftDiv (X.pinHistoryAction g b β)
      (fun r x => X.pinFieldMatrix D i (X.pinHistory r) x a) (X.pinConfig q) -
      ∑ x, X.pinFieldMatrix D i q x a *
        liftBasisDeriv x (fun r => C (X.pinHistory r) a c) (X.pinConfig q)) *
          X.pinFieldMatrix D i q y c) =
      X.pinField D i (fun c => ∑ a, (C q a c *
        (liftBasisDeriv a (X.pinLevelAction g b β i q) (q i) +
          X.pinTotalScore D g b β i q a) -
        liftBasisDeriv a (fun v => C (Function.update q i v) a c) (q i))) q y := by
  have hD (a : LiftLabel (X.Grp i) n) :
      liftDiv (X.pinHistoryAction g b β)
        (fun r x => X.pinFieldMatrix D i (X.pinHistory r) x a) (X.pinConfig q) =
      liftBasisDeriv a (X.pinLevelAction g b β i q) (q i) +
        X.pinTotalScore D g b β i q a := hd a
  have hder (a c : LiftLabel (X.Grp i) n) :
      (∑ x, X.pinFieldMatrix D i q x a * liftBasisDeriv x
        (fun r => C (X.pinHistory r) a c) (X.pinConfig q)) =
        liftBasisDeriv a (fun v => C (Function.update q i v) a c) (q i) :=
    along_future D i C hf (fun M => M a c) (hs a c) q a
  simp_rw [hD, hder]
  rw [field_entry, sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  ring

end

end PinHistoryWedge

open PinHistoryWedge

theorem PinHistoryWedge.proof : PinHistoryWedge.Stmt := by
  classical
  intro n L J inst X D g b β hn hcompat hreg haction i hs C ha hf hC q
  funext y
  have hd (a : LiftLabel (X.Grp i) n) :=
    (PinDescent.proof X D g b β hn hcompat hreg haction i hs a).2 q
  have hP := field_matrix_smooth D i hs
  have hw := tensor_div (X.pinHistoryAction g b β)
    (fun r => X.pinFieldMatrix D i (X.pinHistory r)) (fun r => C (X.pinHistory r))
      hP hC (X.pinConfig q) (ha q) y
  have he : X.pinHistory (X.pinConfig q) = q := rfl
  rw [he] at hw
  rw [hw, first_term D g b β i C hf hC q y hd]
  have hb := congrFun (weighted_bracket D i hs q (C q)) y
  rw [weighted_apply] at hb
  rw [hb]
  simp only [Pi.add_apply, Pi.sub_apply]
  -- Combine the endpoint divergence with the bracket contribution.
  simp only [field_entry, level_div_split, mul_add, sum_add_distrib,
    neg_div, mul_neg, sum_neg_distrib]
  ring

end SigmaModel

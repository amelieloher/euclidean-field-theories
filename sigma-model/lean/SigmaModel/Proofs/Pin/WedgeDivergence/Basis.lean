module

public import SigmaModel.Statements.Pin.History
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Tools.History.RotationDerivative

/-! Rotation basis identities for PinWedgeDivergence and PinDiagonal, L4334–L4348. -/

public section

open scoped Matrix RealInnerProductSpace
open Finset

namespace SigmaModel.PinWedge

open Bg

variable {X : Type*} {n : ℕ}

open Classical in
theorem generator_basis (a : LiftLabel X n) (x : X) :
    liftGenerator (pinBasis a) x = if x = a.1 then planeGenerator a.2 else 0 := by
  classical
  unfold liftGenerator
  by_cases h : x = a.1
  · subst x
    rw [ite_eq_left (by simp), sum_eq_single a.2]
    · simp [pinBasis]
    · intro b _ hb
      have he : (a.1, b) ≠ a := fun e => hb (congrArg Prod.snd e)
      have hz : pinBasis a (a.1, b) = 0 := by simp [pinBasis, he]
      rw [hz]
      ext v i
      simp
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro b _
    have he : (x, b) ≠ a := fun e => h (congrArg Prod.fst e)
    have hz : pinBasis a (x, b) = 0 := by simp [pinBasis, he]
    rw [hz]
    ext v i
    simp

theorem comm_skew (A B : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (hB : SpinSkew B) :
    SpinSkew (A * B - B * A) := by
  intro u v
  simp only [sub_apply, mul_apply_eq_comp,
    inner_sub_left, inner_sub_right, neg_sub]
  rw [hA, hB, hB, hA]
  ring

theorem comm_same_site (a b : LiftLabel X n) (x : X) :
    liftGenerator (pinComm (pinBasis a) (pinBasis b)) x =
      liftGenerator (pinBasis a) x * liftGenerator (pinBasis b) x -
      liftGenerator (pinBasis b) x * liftGenerator (pinBasis a) x := by
  unfold liftGenerator
  exact LiftUncut.generator_of_coords _ (comm_skew _ _
    (LiftUncut.generator_skew _ _) (LiftUncut.generator_skew _ _))

open Classical in
theorem comm_coord (a b : LiftLabel X n) (x : X) (c : RotPlane n) :
    pinComm (pinBasis a) (pinBasis b) (x,c) =
      if x = a.1 ∧ x = b.1 then
        liftPlaneCoord c (planeGenerator a.2 * planeGenerator b.2 -
          planeGenerator b.2 * planeGenerator a.2) else 0 := by
  classical
  simp only [pinComm, generator_basis]
  split_ifs <;> first | rfl | contradiction | (exfalso; tauto) | simp [liftPlaneCoord, spinMatrix]

end SigmaModel.PinWedge




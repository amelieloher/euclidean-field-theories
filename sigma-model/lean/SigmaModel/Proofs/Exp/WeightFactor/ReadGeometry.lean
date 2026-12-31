module

public import SigmaModel.Proofs.Exp.WeightFactor.Geometry
public import SigmaModel.Proofs.Exp.IntegralBase.ReadSets
public import SigmaModel.Proofs.Exp.IntegralBase.MotionLocal

/-! # Common read sets for the mixed-factor integral (L7073–L7092). -/

public section

namespace SigmaModel.WeightFactor.Common

open IntegralBase

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] {X Y : StepOn 𝕜 n G G'} (h : Common X Y)

include h

theorem parent (V : Config G' n) : X.parent V = Y.parent V := by
  rw [h.same]
  rfl

theorem edges (B : Finset G') : X.edges B = Y.edges B := by
  rw [h.same]
  rfl

theorem rows (B : Finset G') (m : Finset (Mark G G')) :
    X.rows B m = Y.rows B m := by
  rw [h.same]
  rfl

theorem physicalSites (B : Finset G') (C : Finset (StepLabel G G')) :
    IntegralBase.physicalSites X B C = IntegralBase.physicalSites Y B C := by
  rw [h.same]
  rfl

theorem readSites (B : Finset G') (C : Finset (StepLabel G G')) :
    IntegralBase.readSites X B C = IntegralBase.readSites Y B C := by
  rw [h.same]
  rfl

theorem heldSites (s : StepState n G G') (C : Finset (StepLabel G G')) :
    IntegralBase.heldSites X s C = IntegralBase.heldSites Y s C := by
  rw [h.same]
  rfl

theorem moveInput (I : Finset G) {j : ℕ} (A : Fin j → G' → Skew n) (z : Fin j → ℝ)
    (q : Config G n) :
    X.moveInput I A z q = Y.moveInput I A z q := by
  rw [h.same]
  rfl

theorem att (s : StepState n G G') (P : Finset G') : X.att s P = Y.att s P := by
  rw [h.same]
  rfl

theorem cutA (z : ℝ) : X.cutA z = Y.cutA z := by
  rw [h.same]
  rfl

theorem cutB (z : ℝ) : X.cutB z = Y.cutB z := by
  rw [h.same]
  rfl

theorem coord (V : Config G' n) (q : Config G n) : X.coord V q = Y.coord V q := by
  rw [h.same]
  rfl

theorem turnSq (V : Config G' n) (q : Config G n) : X.turnSq V q = Y.turnSq V q := by
  rw [h.same]
  rfl

end SigmaModel.WeightFactor.Common

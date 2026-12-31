module

public import SigmaModel.Proofs.Pin.Transport.Transport
public import SigmaModel.Proofs.Pin.Transport.Projection

/-! PinTransportSplit, L4619–L4624: the vertical cutoff error and the physical residual. -/

public section

namespace SigmaModel

open PinTransportCalc

private theorem residual_split {G : Type} {n : ℕ} (q : Config G n)
    (F H : LiftLabel G n → ℝ) (χ : G → ℝ) (x : G) :
    let a : LiftLabel G n → ℝ := fun l => H l + χ l.1 * pinVertical q (F - H) l
    let ξ := F - pinVertical q a
    (∀ τ, pinVertical q ξ (x, τ) = (1 - χ x) * pinVertical q (F - H) (x, τ)) ∧
      liftGenerator ξ x (q x) = liftGenerator F x (q x) := by
  intro a ξ
  have ha : a = fun l => H l - (-χ l.1) * pinVertical q (F - H) l := by
    funext l
    change H l + χ l.1 * pinVertical q (F - H) l = _
    ring
  constructor
  · intro τ
    change pinVertical q (F - pinVertical q a) (x, τ) = _
    rw [vertical_sub, vertical_idem, ha,
      vertical_sub_scaled q H (pinVertical q (F - H)) (fun y => -χ y) x τ,
      vertical_idem, vertical_sub]
    ring
  · exact action_sub_vertical q F a x

theorem PinTransportSplit.proof : PinTransportSplit.Stmt := by
  intro n L J inst X R k A i hi q x
  dsimp only
  let v : Config (X.Grp i) n := q i.castSucc
  let V : Config (X.Grp (i.val + 1)) n := q i.succ
  let D := R.lift i
  let s := Real.log D.strength
  let hT := R.atLevel X k A (i.val + 1) q
  let H := D.pinTransport R.transport X i v V hT.1
  let C := fun r => D.pinLocal R.order X i r V hT.1 hT.2
  let E := X.pinConditionalAction R.grid R.strength R.beta i V
  let χ := fun y => D.pinCutoff X i y y (s ^ 26) (s / 3) (s / 2) v V
  let F := D.pinFieldSource X i v V hT - pinDiv E C v
  have hstep : (R.atLevel X k A i q).1 =
      (fun a => H a + χ a.1 * pinVertical v (F - H) a) := by
    rw [PinRun.atLevel_step X R k A i hi q]
    rfl
  have herr : R.stepError X k A i q = F - pinVertical v (R.atLevel X k A i q).1 := rfl
  rw [herr, hstep]
  exact residual_split v F H χ x

end SigmaModel

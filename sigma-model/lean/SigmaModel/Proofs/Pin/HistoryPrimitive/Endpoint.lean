module

public import SigmaModel.Proofs.Pin.HistoryPrimitive.Recursion

/-! The vertical endpoint in the PinHistoryPrimitive telescope (L4689–L4693). -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryPrimitive

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
variable (R : PinRun n L) (k : Fin (J + 1))
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

/-- The vertical arrays placed at their own history levels. -/
@[expose] def verticalHistory (q : X.LocHistory J n) : LiftLabel (X.PinSite J) n → ℝ :=
  fun a => if a.1.1.val ≤ k.val then verticalArray R k A q a.1.1 (a.1.2, a.2) else 0

theorem endpoint (q : X.LocHistory J n)
    (hA : DependsOn A {l | k.val ≤ l.val})
    (hvert : ∀ x, liftGenerator (A q) x (q k x) = 0) :
    X.pinField R.lift k (A q) q +
      (∑ i : Fin J, if i.val < k.val then X.pinField R.lift i (forcing R k A q i) q else 0) =
    verticalHistory R k A q := by
  classical
  funext a
  rcases a with ⟨⟨l, x⟩, τ⟩
  by_cases hl : l.val ≤ k.val
  · have h := PinHistoryWedge.recurrence_sum R.lift q k (verticalArray R k A q)
      (forcing R k A q) (vertical_recurrence R k A q hA) l hl
    rw [vertical_top R k A q hvert] at h
    have he := congrFun h (x, τ)
    simp only [verticalHistory, ite_eq_left hl, Pi.add_apply, Finset.sum_apply, TorusChain.pinField]
    rw [he]
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    apply sum_congr rfl
    intro i _
    split <;> rfl
  · have hlt : k.val < l.val := by omega
    simp only [verticalHistory, ite_eq_right hl, Pi.add_apply, TorusChain.pinField,
      PinHistoryWedge.product_above R.lift q hlt, Matrix.zero_mulVec, Pi.zero_apply,
      zero_add, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : i.val < k.val
    · rw [ite_eq_left hi]
      change (X.pinProduct R.lift l i q *ᵥ forcing R k A q i) (x, τ) = 0
      rw [PinHistoryWedge.product_above R.lift q (hi.trans hlt), Matrix.zero_mulVec]
      rfl
    · rw [ite_eq_right hi]
      rfl

theorem endpoint_zero (q : X.LocHistory J n) :
    pinOne (verticalHistory R k A q) (X.pinConfig q) = 0 := by
  funext I
  let x := (I 0).1
  have hz : liftGenerator (verticalHistory R k A q) x (X.pinConfig q x) = 0 := by
    obtain ⟨l, y⟩ := x
    by_cases hl : l.val ≤ k.val
    · have he : liftGenerator (verticalHistory R k A q) ⟨l, y⟩ =
          liftGenerator (verticalArray R k A q l) y := by
        unfold liftGenerator
        simp only [verticalHistory, ite_eq_left hl]
      rw [he]
      exact (CostFixedRotation.vertical_properties (q l) (R.atLevel X k A l q).1 y).1
    · simp [liftGenerator, verticalHistory, hl]
  exact congrArg (fun v : Amb n => v (I 0).2) hz

end

end SigmaModel.PinHistoryPrimitive

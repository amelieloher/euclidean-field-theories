module

public import SigmaModel.Proofs.Pin.HistoryPrimitive.Divergence
public import SigmaModel.Proofs.Pin.HistoryPrimitive.Endpoint

/-! PinHistoryPrimitive, t.pin.primitive/identity, L4685–L4693. -/

public section

open scoped Matrix
open Finset

namespace SigmaModel

namespace PinHistoryPrimitive

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
variable (R : PinRun n L) (k : Fin (J + 1))
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

private theorem forcing_combination (q : X.LocHistory J n) (i : Fin J) :
    X.pinField R.lift i
        (fun a => X.pinLevelDiv R.grid R.strength R.beta i.castSucc
          (R.tensor X k A i) q a + score R k A q i a) q -
      X.pinField R.lift i (outgoingBracket R k A q i) q +
      X.pinField R.lift i (R.stepError X k A i q - score R k A q i) q =
    -X.pinField R.lift i (forcing R k A q i) q := by
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, PinHistoryWedge.field_entry,
    forcing, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

private theorem telescope_assembly (q : X.LocHistory J n) :
    (∑ i : Fin J, if i.val < k.val then X.pinField R.lift i
      (fun a => X.pinLevelDiv R.grid R.strength R.beta i.castSucc
        (R.tensor X k A i) q a + score R k A q i a) q else 0) -
      (∑ i : Fin J, if i.val < k.val then X.pinField R.lift i
        (outgoingBracket R k A q i) q else 0) +
      (∑ i : Fin J, if i.val < k.val then X.pinField R.lift i
        (R.stepError X k A i q - score R k A q i) q else 0) =
    -(∑ i : Fin J, if i.val < k.val then X.pinField R.lift i
      (forcing R k A q i) q else 0) := by
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < k.val
  · simpa only [ite_eq_left hi] using forcing_combination R k A q i
  · simp [hi]

end

end PinHistoryPrimitive

open PinHistoryPrimitive in
theorem PinHistoryPrimitive.proof : PinHistoryPrimitive.Stmt := by
  classical
  intro n L J inst R X k A S hstart hn hc hr ha hs ht q
  change pinOne (X.pinField R.lift k (A q) q) (X.pinConfig q) =
    pinOne (pinDiv (X.pinHistoryAction R.grid R.strength R.beta)
      (historyTensor R k A) (X.pinConfig q) +
      ∑ i : Fin J, if i.val < k.val then
        X.pinField R.lift i (R.stepError X k A i q - score R k A q i) q else 0)
      (X.pinConfig q)
  rw [history_div R k A hn hc hr ha hs ht q, telescope_assembly R k A q]
  have h := endpoint R k A q hstart.1.2 (fun x => (hstart.2.2.1 q x).2)
  obtain ⟨f, hf⟩ := one_linear (X.pinConfig q)
  have hz : f (verticalHistory R k A q) = 0 := by
    rw [hf, endpoint_zero]
  have he := congrArg f h
  rw [map_add, hz] at he
  rw [← hf, ← hf, map_neg]
  exact eq_neg_of_add_eq_zero_left he

end SigmaModel

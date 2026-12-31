module

public import SigmaModel.Proofs.Pin.HistoryPrimitive.Recursion

/-! Sum the history wedge formulas in PinHistoryPrimitive, L4685–L4687. -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryPrimitive

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
variable (R : PinRun n L) (k : Fin (J + 1))
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

/-- The history tensor built from the local tensors below the stopping level. -/
@[expose] def historyTensor (r : Config (X.PinSite J) n) :
    Matrix (LiftLabel (X.PinSite J) n) (LiftLabel (X.PinSite J) n) ℝ :=
  ∑ i : Fin J, if i.val < k.val then
    liftTensor (X.pinFieldMatrix R.lift i (X.pinHistory r))
      (R.tensor X k A i (X.pinHistory r)) else 0

/-- The score contraction at a single creation level. -/
@[expose] def score (q : X.LocHistory J n) (i : Fin J) : LiftLabel (X.Grp i) n → ℝ :=
  pinInsert (X.pinTotalScore R.lift R.grid R.strength R.beta i q) (R.tensor X k A i q)

private theorem outgoing_sum (q : X.LocHistory J n) (l : Fin J) :
    (∑ i : Fin J, if l.val < i.val ∧ i.val < k.val then
      X.pinField R.lift l (pinBracketTwo ((R.lift l).kernel X l)
        (liftTensor (X.pinProduct R.lift (l+1) i q) (R.tensor X k A i q))
        (q l.castSucc) (q l.succ)) q else 0) =
    if l.val < k.val then X.pinField R.lift l (outgoingBracket R k A q l) q else 0 := by
  classical
  by_cases hl : l.val < k.val
  · rw [ite_eq_left hl, outgoingBracket, tensor_recurrence R k A q _ (by omega),
      bracket_sum, field_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : l.val < i.val ∧ i.val < k.val
    · rw [ite_eq_left hi, ite_eq_left (show l.val+1 ≤ i.val ∧ i.val < k.val by omega)]
    · rw [ite_eq_right hi, ite_eq_right (show ¬ (l.val+1 ≤ i.val ∧ i.val < k.val) by omega)]
      have hz : pinBracketTwo ((R.lift l).kernel X l) 0 (q l.castSucc) (q l.succ) = 0 := by
        funext a
        simp [pinBracketTwo]
      rw [hz, field_zero]
  · rw [ite_eq_right hl]
    apply sum_eq_zero
    intro i _
    exact ite_eq_right (by omega)

private theorem sum_brackets (q : X.LocHistory J n) :
    (∑ i : Fin J, if i.val < k.val then
      ∑ l : Fin J, if l.val < i.val then
        X.pinField R.lift l (pinBracketTwo ((R.lift l).kernel X l)
          (liftTensor (X.pinProduct R.lift (l+1) i q) (R.tensor X k A i q))
          (q l.castSucc) (q l.succ)) q else 0 else 0) =
    ∑ l : Fin J, if l.val < k.val then X.pinField R.lift l (outgoingBracket R k A q l) q
      else 0 := by
  classical
  calc
    _ = ∑ i : Fin J, ∑ l : Fin J, if l.val < i.val ∧ i.val < k.val then
        X.pinField R.lift l (pinBracketTwo ((R.lift l).kernel X l)
          (liftTensor (X.pinProduct R.lift (l+1) i q) (R.tensor X k A i q))
          (q l.castSucc) (q l.succ)) q else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i.val < k.val <;> simp [hi]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun l _ => outgoing_sum R k A q l)

open PinHistoryWedge in
theorem history_div (hn : 3 ≤ n) (hc : X.IsCompatible R.grid J)
    (hr : ∃ K : ℕ → ℝ, ∀ i < J, (R.grid i).IsRegular K ∧ 0 < R.strength i)
    (ha : ∀ i : Fin (J+1), PinSmooth (X.locAction (n := n) R.grid R.strength R.beta i))
    (hs : StepSmooth (X := X) R.lift k)
    (ht : ∀ (i : Fin J), i.val < k.val → X.IsLocFuture i.val (R.tensor X k A i) ∧
      (∀ q, PinAlternating (R.tensor X k A i q)) ∧
      ∀ a b, PinSmooth (fun q => R.tensor X k A i (X.pinHistory q) a b))
    (q : X.LocHistory J n) :
    pinDiv (X.pinHistoryAction R.grid R.strength R.beta) (historyTensor R k A)
        (X.pinConfig q) =
      (∑ i : Fin J, if i.val < k.val then
        X.pinField R.lift i
          (fun a => X.pinLevelDiv R.grid R.strength R.beta i.castSucc
            (R.tensor X k A i) q a + score R k A q i a) q else 0) -
      ∑ l : Fin J, if l.val < k.val then
        X.pinField R.lift l (outgoingBracket R k A q l) q else 0 := by
  classical
  let C (i : Fin J) (r : Config (X.PinSite J) n) :=
    if i.val < k.val then liftTensor (X.pinFieldMatrix R.lift i (X.pinHistory r))
      (R.tensor X k A i (X.pinHistory r)) else 0
  have hC (i : Fin J) (a b : LiftLabel (X.PinSite J) n) :
      PinSmooth (fun r => C i r a b) := by
    by_cases hi : i.val < k.val
    · simp only [C, ite_eq_left hi, PinHistoryWedge.tensor_entry]
      exact smooth_sum (fun c => smooth_sum (fun d =>
        smooth_mul (smooth_mul ((ht i hi).2.2 c d)
          (field_matrix_smooth R.lift i.castSucc (fun j hj => hs j (hj.trans hi)) a c))
          (field_matrix_smooth R.lift i.castSucc (fun j hj => hs j (hj.trans hi)) b d)))
    · simpa [C, hi] using (smooth_const (G := X.PinSite J) (n := n) 0)
  change pinDiv _ (fun r => ∑ i, C i r) _ = _
  rw [div_sum _ C hC]
  have hw (i : Fin J) :
      pinDiv (X.pinHistoryAction R.grid R.strength R.beta) (C i) (X.pinConfig q) =
      (if i.val < k.val then X.pinField R.lift i
        (fun a => X.pinLevelDiv R.grid R.strength R.beta i.castSucc
          (R.tensor X k A i) q a + score R k A q i a) q else 0) -
      (if i.val < k.val then ∑ l : Fin J, if l.val < i.val then
        X.pinField R.lift l (pinBracketTwo ((R.lift l).kernel X l)
          (liftTensor (X.pinProduct R.lift (l+1) i q) (R.tensor X k A i q))
          (q l.castSucc) (q l.succ)) q else 0 else 0) := by
    by_cases hi : i.val < k.val
    · simp only [C, ite_eq_left hi]
      exact PinHistoryWedge.proof X R.lift R.grid R.strength R.beta hn hc hr ha
        i.castSucc (fun j hj => hs j (hj.trans hi)) (R.tensor X k A i)
        (ht i hi).2.1 (ht i hi).1 (ht i hi).2.2 q
    · rw [ite_eq_right hi, ite_eq_right hi, sub_zero]
      funext a
      simp [C, hi, pinDiv, liftDiv, basisDeriv_const]
  simp_rw [hw]
  rw [sum_sub_distrib, sum_brackets]

end

end SigmaModel.PinHistoryPrimitive

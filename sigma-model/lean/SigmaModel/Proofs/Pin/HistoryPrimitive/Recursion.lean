module

public import SigmaModel.Proofs.Pin.HistoryPrimitive.Algebra
public import SigmaModel.Proofs.Pin.HistoryWedge.Proof
public import SigmaModel.Proofs.Pin.Transport.Transport
public import SigmaModel.Proofs.Pin.Inputs.Future

/-! The recursion of PinHistoryPrimitive at a frozen history (L4685–L4689). -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryPrimitive

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
variable (R : PinRun n L) (k : Fin (J + 1))
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

open PinHistoryWedge in
theorem tensor_recurrence (q : X.LocHistory J n) (l : ℕ) (hl : l ≤ k.val) :
    (R.atLevel X k A l q).2 =
      ∑ i : Fin J, if l ≤ i.val ∧ i.val < k.val then
        liftTensor (X.pinProduct R.lift l i q) (R.tensor X k A i q) else 0 := by
  classical
  induction hm : k.val - l generalizing l with
  | zero =>
    have he : l = k.val := by omega
    subst l
    rw [PinRun.atLevel_top]
    apply Eq.symm
    apply sum_eq_zero
    intro i _
    rw [ite_eq_right (by omega)]
  | succ m ih =>
    have hlt : l < k.val := by omega
    let j : Fin J := ⟨l, by omega⟩
    have hj : j.val = l := rfl
    have hs := ((PinTransport.proof X R k A).2 j (by omega) q).1
    change (R.atLevel X k A l q).2 = R.tensor X k A j q +
      liftTensor ((R.lift j).kernel X j (q j.castSucc) (q j.succ))
        (R.atLevel X k A (l + 1) q).2 at hs
    rw [hs, ih (l+1) (by omega) (by omega), tensor_sum, ← step_eq]
    have hterm (i : Fin J) :
        (if l ≤ i.val ∧ i.val < k.val then
          liftTensor (X.pinProduct R.lift l i q) (R.tensor X k A i q) else 0) =
        (if i = j then R.tensor X k A j q else 0) +
        liftTensor (X.liftHistoryStep R.lift q j)
          (if l + 1 ≤ i.val ∧ i.val < k.val then
            liftTensor (X.pinProduct R.lift (l + 1) i q) (R.tensor X k A i q) else 0) := by
      rcases lt_trichotomy i.val l with hi | hi | hi
      · have hn : i ≠ j := fun e => by subst i; omega
        simp [show ¬ (l ≤ i.val ∧ i.val < k.val) by omega,
          show ¬ (l < i.val ∧ i.val < k.val) by omega, hn, liftTensor]
      · have he : i = j := Fin.ext hi
        subst i
        change (if l ≤ l ∧ l < k.val then liftTensor (X.pinProduct R.lift l l q)
          (R.tensor X k A j q) else 0) = _
        simp [hj, hlt, product_self, liftTensor]
      · have hn : i ≠ j := fun e => by subst i; omega
        by_cases hki : i.val < k.val
        · simp only [ite_eq_left (show l ≤ i.val ∧ i.val < k.val by omega),
            ite_eq_left (show l+1 ≤ i.val ∧ i.val < k.val by omega), ite_eq_right hn, zero_add]
          rw [CostLiftTwo.pinProduct_first R.lift q hi, CostLiftTwo.tensor_comp]
        · simp [hki, hn, liftTensor]
    simp_rw [hterm, sum_add_distrib]
    simp

theorem level_div_frozen (q : X.LocHistory J n) (i : Fin J)
    (hA : DependsOn A {l | k.val ≤ l.val}) :
    X.pinLevelDiv R.grid R.strength R.beta i.castSucc (R.tensor X k A i) q =
      pinDiv (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
        (fun v => (R.lift i).pinLocal R.order X i v (q i.succ)
          (R.atLevel X k A (i.val + 1) q).1 (R.atLevel X k A (i.val + 1) q).2)
        (q i.castSucc) := by
  classical
  unfold TorusChain.pinLevelDiv TorusChain.pinLevelAction
  rw [dite_eq_left (show i.castSucc.val < J from i.isLt)]
  change pinDiv (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ)) _ _ = _
  congr 1
  funext v
  have hne : i.succ ≠ i.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hpair := PinInputs.atLevel_depends R k A hA (i.val + 1)
    (show ∀ j ∈ {l : Fin (J+1) | i.val + 1 ≤ l.val},
      Function.update q i.castSucc v j = q j from by
        intro j hj
        apply Function.update_of_ne
        intro h
        subst j
        exact (Nat.not_succ_le_self i.val) hj)
  simp only [PinRun.tensor, TorusChain.pinLocalAt, Function.update_self,
    Function.update_of_ne hne, hpair]

/-- The bracket applied to the entire outgoing tensor. -/
@[expose] def outgoingBracket (q : X.LocHistory J n) (i : Fin J) :
    LiftLabel (X.Grp i) n → ℝ :=
  pinBracketTwo ((R.lift i).kernel X i) (R.atLevel X k A (i.val + 1) q).2
    (q i.castSucc) (q i.succ)

/-- The vertical array at a level, irrespective of the raw transported coefficients. -/
@[expose] def verticalArray (q : X.LocHistory J n) (i : Fin (J+1)) :
    LiftLabel (X.Grp i) n → ℝ :=
  pinVertical (q i) (R.atLevel X k A i q).1

/-- The forcing of the recurrence before applying the history lift. -/
@[expose] def forcing (q : X.LocHistory J n) (i : Fin J) : LiftLabel (X.Grp i) n → ℝ :=
  fun a => outgoingBracket R k A q i a -
    X.pinLevelDiv R.grid R.strength R.beta i.castSucc (R.tensor X k A i) q a -
    R.stepError X k A i q a

theorem vertical_recurrence (q : X.LocHistory J n)
    (hA : DependsOn A {l | k.val ≤ l.val}) (i : Fin J) (hi : i.val < k.val) :
    verticalArray R k A q i.castSucc =
      X.liftHistoryStep R.lift q i *ᵥ verticalArray R k A q i.succ +
        forcing R k A q i := by
  have h := ((PinTransport.proof X R k A).2 i hi q).2
  dsimp only [LiftStepData.pinFieldSource] at h
  funext a
  rw [PinHistoryWedge.step_eq]
  unfold forcing
  rw [level_div_frozen R k A q i hA]
  unfold verticalArray outgoingBracket
  have ha := congrFun h a
  simp only [Pi.add_apply, Fin.val_castSucc, Fin.val_succ] at ha ⊢
  linarith

theorem vertical_top (q : X.LocHistory J n)
    (hA : ∀ x, liftGenerator (A q) x (q k x) = 0) :
    verticalArray R k A q k = A q := by
  unfold verticalArray
  rw [PinRun.atLevel_top]
  funext a
  obtain ⟨x, τ⟩ := a
  have he := PinTransportCalc.coeff_eq_vertical_add_velocity (q k) (A q) x τ
  rw [hA x] at he
  simpa using he.symm

end

end SigmaModel.PinHistoryPrimitive

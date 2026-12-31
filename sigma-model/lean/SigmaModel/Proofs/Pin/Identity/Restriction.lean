module

public import SigmaModel.Proofs.Pin.Identity.Smooth
public import SigmaModel.Proofs.Cost.LiftTwo.Action

/-! Microscopic components of history tensors, L4694 of PinPrimitiveIdentity. -/

public section

open scoped Matrix
namespace SigmaModel.PinIdentity

open FormCalc

variable {n J L : ℕ} [NeZero L] {X : TorusChain}

/-- Include a microscopic site into the flattened history. -/
@[expose] def bottomSite (x : X.Grp 0) : X.PinSite J := ⟨0, x⟩

/-- Include a microscopic component into the flattened history. -/
@[expose] def bottomIdx {p : ℕ} (I : Idx (X.Grp 0) n p) : Idx (X.PinSite J) n p :=
  fun j => (bottomSite (I j).1, (I j).2)

/-- Restrict the coefficient array of a history rotation to level zero. -/
@[expose] def bottomCoeff (A : LiftLabel (X.PinSite J) n → ℝ) : LiftLabel (X.Grp 0) n → ℝ :=
  fun a => A (bottomSite a.1, a.2)

theorem pinOne_bottom (A : LiftLabel (X.PinSite J) n → ℝ)
    (q : X.LocHistory J n) (I : Idx (X.Grp 0) n 1) :
    pinOne A (X.pinConfig q) (bottomIdx I) =
      pinOne (bottomCoeff A) (q 0) I := by
  unfold bottomCoeff bottomIdx bottomSite
  rfl

theorem pinOne_field_bottom (D : ℕ → LiftStepData n L) (i : ℕ)
    (A : LiftLabel (X.Grp i) n → ℝ) (q : X.LocHistory J n) (I : Idx (X.Grp 0) n 1) :
    pinOne (X.pinField D i A q) (X.pinConfig q) (bottomIdx I) =
      pinOne (X.pinProduct D 0 i q *ᵥ A) (q 0) I := by
  unfold bottomIdx bottomSite
  rfl

theorem pinOne_add {G : Type*} (q : Config G n) (A B : LiftLabel G n → ℝ) :
    pinOne (A + B) q = pinOne A q + pinOne B q := by
  funext I
  simp [pinOne, oneArr, liftGenerator, add_smul, Finset.sum_add_distrib]

theorem pinOne_zero {G : Type*} (q : Config G n) : pinOne 0 q = 0 := by
  funext I
  simp [pinOne, oneArr, liftGenerator]

theorem pinOne_sum {G I : Type*} (s : Finset I)
    (A : I → LiftLabel G n → ℝ) (q : Config G n) :
    pinOne (∑ i ∈ s, A i) q = ∑ i ∈ s, pinOne (A i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pinOne_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, pinOne_add, ih]

/-- The microscopic restriction of the lift matrix is the ordinary lift product. -/
private theorem eval_fieldMatrix (D : ℕ → LiftStepData n L) (i : ℕ)
    (q : X.LocHistory J n) (x : X.Grp 0 × Fin n) (b : LiftLabel (X.Grp i) n) :
    (CostLiftTwo.rotEval (X.pinConfig q) * X.pinFieldMatrix D i q)
        (bottomSite x.1, x.2) b =
      (CostLiftTwo.rotEval (G := X.Grp 0) (q 0) * X.pinProduct D 0 i q) x b := by
  classical
  let M (a : LiftLabel (X.PinSite J) n) := X.pinFieldMatrix D i q a b
  let N (a : LiftLabel (X.Grp 0) n) := X.pinProduct D 0 i q a b
  have hm : bottomCoeff M = N := by
    funext a
    exact fieldMatrix_apply D i q (bottomSite a.1, a.2) b
  let I : Idx (X.Grp 0) n 1 := fun _ => x
  have h := pinOne_bottom M q I
  rw [hm] at h
  change liftGenerator M (bottomSite x.1) (X.pinConfig q (bottomSite x.1)) x.2 =
    liftGenerator N x.1 (q 0 x.1) x.2 at h
  rw [CostLiftTwo.generator_eval (X.pinConfig q) M (bottomSite x.1, x.2),
    CostLiftTwo.generator_eval (G := X.Grp 0) (q 0) N x] at h
  exact h

/-- Restrict both components of the lifted wedge to microscopic spins. -/
theorem pinTwo_field_bottom (D : ℕ → LiftStepData n L) (i : ℕ)
    (C : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (q : X.LocHistory J n) (I : Idx (X.Grp 0) n 2) :
    pinTwo (liftTensor (X.pinFieldMatrix D i q) C) (X.pinConfig q) (bottomIdx I) =
      pinTwo (liftTensor (X.pinProduct D 0 i q) C) (q 0) I := by
  rw [CostLiftTwo.pinTwo_eval, ← CostLiftTwo.tensor_comp]
  have h := CostLiftTwo.pinTwo_eval (G := X.Grp 0) (q 0)
    (liftTensor (X.pinProduct D 0 i q) C) I
  rw [← CostLiftTwo.tensor_comp] at h
  rw [h]
  simp only [CostLiftTwo.tensor_entry, bottomIdx, eval_fieldMatrix]

/-- The component form of L4694, after moving each descent error to its own level. -/
theorem history_bottom_identity (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n)
    (C : Config (X.PinSite J) n → Matrix (LiftLabel (X.PinSite J) n)
      (LiftLabel (X.PinSite J) n) ℝ)
    (h : pinOne (X.pinField R.lift k (A q) q) (X.pinConfig q) =
      pinOne (pinDiv (X.pinHistoryAction R.grid R.strength R.beta) C (X.pinConfig q) +
        ∑ i : Fin J, if i.val < k.val then X.pinField R.lift i
          (R.stepError X k A i q -
            pinInsert (X.pinTotalScore R.lift R.grid R.strength R.beta i q)
              (R.tensor X k A i q)) q else 0) (X.pinConfig q))
    (I : Idx (X.Grp 0) n 1) :
    pinOne (X.pinProduct R.lift 0 k q *ᵥ A q) (q 0) I =
      pinOne (pinDiv (X.pinHistoryAction R.grid R.strength R.beta) C (X.pinConfig q))
        (X.pinConfig q) (bottomIdx I) +
        ∑ i : Fin J, if i.val < k.val then
          pinOne (X.pinProduct R.lift 0 i q *ᵥ R.error X k A i q) (q 0) I else 0 := by
  classical
  let ξ (i : Fin J) := R.stepError X k A i q -
    pinInsert (X.pinTotalScore R.lift R.grid R.strength R.beta i q) (R.tensor X k A i q)
  have h' := congrFun h (bottomIdx I)
  rw [pinOne_field_bottom, pinOne_add] at h'
  change _ = _ + pinOne
    (∑ i : Fin J, if i.val < k.val then X.pinField R.lift i (ξ i) q else 0)
    (X.pinConfig q) (bottomIdx I) at h'
  have hb :
      bottomCoeff (∑ i : Fin J, if i.val < k.val then X.pinField R.lift i (ξ i) q else 0) =
        ∑ i : Fin J, if i.val < k.val then X.pinProduct R.lift 0 i q *ᵥ ξ i else 0 := by
    funext a
    simp only [bottomCoeff, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  let q0 : Config (X.Grp 0) n := q 0
  have he := pinOne_bottom
    (∑ i : Fin J, if i.val < k.val then X.pinField R.lift i (ξ i) q else 0) q I
  change _ = pinOne (bottomCoeff _) q0 I at he
  rw [hb, score_redistribution R k A q] at he
  rw [h', he]
  congr 1
  rw [pinOne_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rfl
  · exact congrFun (pinOne_zero q0) I

end SigmaModel.PinIdentity

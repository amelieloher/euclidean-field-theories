module

public import SigmaModel.Proofs.Pin.HistoryWedge.Bracket
public import SigmaModel.Proofs.Pin.HistoryWedge.Telescope
public import SigmaModel.Proofs.Pin.HistoryWedge.Divergence
public import SigmaModel.Proofs.Pin.Brackets.Recurrence

/-! Weighted history bracket recurrence and telescope, L4357–L4368. -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryWedge

noncomputable section

variable {X : TorusChain} {n L J : ℕ} [NeZero L]

abbrev StepSmooth (D : ℕ → LiftStepData n L) (i : Fin (J + 1)) :=
  ∀ (j : Fin J), j.val < i.val → ∀ a b,
    PinSmooth (fun q : Config (X.PinSite J) n => X.liftHistoryStep D (X.pinHistory q) j a b)

theorem step_eq (D : ℕ → LiftStepData n L) (q : X.LocHistory J n) (l : Fin J) :
    X.liftHistoryStep D q l = (D l).kernel X l (q l.castSucc) (q l.succ) := by
  simp [TorusChain.liftHistoryStep, l.isLt]

theorem step_smooth_left (D : ℕ → LiftStepData n L) (i : Fin (J + 1))
    (hs : StepSmooth (X := X) D i) (q : X.LocHistory J n) (l : Fin J) (hl : l.val < i.val)
    (a : LiftLabel (X.Grp l) n) (b : LiftLabel (X.Grp (l.val + 1)) n) :
    PinSmooth (fun v => (D l).kernel X l v (q l.succ) a b) := by
  classical
  have h := smooth_slice q l.castSucc (fun r => X.liftHistoryStep D r l a b) (hs l hl a b)
  have hne : l.succ ≠ l.castSucc := by
    intro e
    have := congrArg Fin.val e
    simp at this
  simpa only [step_eq, Function.update_self, Function.update_of_ne hne,
    Fin.val_castSucc, Fin.val_succ] using h

theorem step_smooth_right (D : ℕ → LiftStepData n L) (i : Fin (J + 1))
    (hs : StepSmooth (X := X) D i) (q : X.LocHistory J n) (l : Fin J) (hl : l.val < i.val)
    (a : LiftLabel (X.Grp l) n) (b : LiftLabel (X.Grp (l.val + 1)) n) :
    PinSmooth (fun v => (D l).kernel X l (q l.castSucc) v a b) := by
  classical
  have h := smooth_slice q l.succ (fun r => X.liftHistoryStep D r l a b) (hs l hl a b)
  have hne : l.castSucc ≠ l.succ := by
    intro e
    have := congrArg Fin.val e
    simp at this
  simpa only [step_eq, Function.update_self, Function.update_of_ne hne,
    Fin.val_castSucc, Fin.val_succ] using h

private theorem bracket_above (D : ℕ → LiftStepData n L) (i : Fin (J + 1))
    (q : X.LocHistory J n) (l : Fin (J + 1)) (hl : i.val < l.val)
    (a b : LiftLabel (X.Grp i) n) (y : LiftLabel (X.Grp l) n) :
    fieldBracket (fun r => X.pinFieldMatrix D i (X.pinHistory r)) a b
      (X.pinConfig q) (⟨l,y.1⟩,y.2) = 0 := by
  have hz (c : LiftLabel (X.Grp i) n) (x : X.Grp l) (τ : Bg.RotPlane n) :
      (fun r : Config (X.PinSite J) n => X.pinFieldMatrix D i
        (X.pinHistory r) (⟨l,x⟩,τ) c) = fun _ => 0 := by
    funext r
    rw [field_matrix_apply, product_above D _ hl]
    rfl
  unfold fieldBracket pinComm liftGenerator
  simp_rw [hz, basisDeriv_const]
  have hp (c : LiftLabel (X.Grp i) n) (τ : Bg.RotPlane n) :=
    congrFun (hz c y.1 τ) (X.pinConfig q)
  simp [hp, liftPlaneCoord, Bg.spinMatrix]

/-- Sum a two-label bracket with the half weight on ordered pairs. -/
def weighted {I K : Type*} [Fintype I] (C : Matrix I I ℝ) (F : I → I → K → ℝ) :
    K → ℝ := ∑ a, ∑ b, (C a b / 2) • F a b

theorem weighted_apply {I K : Type*} [Fintype I] (C : Matrix I I ℝ) (F : I → I → K → ℝ)
    (y : K) : weighted C F y = (∑ a, ∑ b, C a b * F a b y) / 2 := by
  simp only [weighted, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [div_mul_eq_mul_div, ← sum_div]

theorem weighted_add {I K : Type*} [Fintype I] (C : Matrix I I ℝ)
    (F G : I → I → K → ℝ) :
    weighted C (fun a b => F a b + G a b) = weighted C F + weighted C G := by
  simp only [weighted, smul_add, sum_add_distrib]

theorem weighted_mulVec {I K H : Type*} [Fintype I] [Fintype K] (C : Matrix I I ℝ)
    (P : Matrix H K ℝ) (F : I → I → K → ℝ) :
    weighted C (fun a b => P *ᵥ F a b) = P *ᵥ weighted C F := by
  simp only [weighted, Matrix.mulVec_sum, Matrix.mulVec_smul]

theorem weighted_bracket (D : ℕ → LiftStepData n L) (i : Fin (J + 1))
    (hs : StepSmooth (X := X) D i) (q : X.LocHistory J n)
    (C : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ) :
    weighted C (fieldBracket (fun r => X.pinFieldMatrix D i (X.pinHistory r))
      · · (X.pinConfig q)) =
      X.pinField D i (fun y => -(∑ a, ∑ b, C a b *
        pinComm (pinBasis a) (pinBasis b) y) / 2) q +
      ∑ l : Fin J, if l.val < i.val then
        X.pinField D l (pinBracketTwo ((D l).kernel X l)
          (liftTensor (X.pinProduct D (l + 1) i q) C) (q l.castSucc) (q l.succ)) q
      else 0 := by
  classical
  let F (l : Fin (J + 1)) : LiftLabel (X.Grp l) n → ℝ :=
    weighted C (fun a b y => fieldBracket (fun r => X.pinFieldMatrix D i (X.pinHistory r))
      a b (X.pinConfig q) (⟨l,y.1⟩, y.2))
  let K (l : Fin J) := pinBracketTwo ((D l).kernel X l)
    (liftTensor (X.pinProduct D (l + 1) i q) C) (q l.castSucc) (q l.succ)
  have htop : F i = fun y => -(∑ a, ∑ b, C a b * pinComm (pinBasis a) (pinBasis b) y) / 2 := by
    have he (a b : LiftLabel (X.Grp i) n) := (PinBracketRecurrence.proof X D i hs
      (pinBasis a) (pinBasis b)).1 q
    funext y
    simp only [F, weighted_apply]
    have he' (a b : LiftLabel (X.Grp i) n) :
        fieldBracket (fun r => X.pinFieldMatrix D i (X.pinHistory r)) a b
          (X.pinConfig q) (⟨i,y.1⟩,y.2) = -pinComm (pinBasis a) (pinBasis b) y :=
      congrFun (he a b) y
    simp_rw [he', mul_neg, sum_neg_distrib]
  have hrec (l : Fin J) (hl : l.val < i.val) :
      F l.castSucc = X.liftHistoryStep D q l *ᵥ F l.succ + K l := by
    have he (a b : LiftLabel (X.Grp i) n) := (PinBracketRecurrence.proof X D i hs
      (pinBasis a) (pinBasis b)).2 l hl q
    have he' (a b : LiftLabel (X.Grp i) n) :
        (fun y : LiftLabel (X.Grp l) n => fieldBracket
          (fun r => X.pinFieldMatrix D i (X.pinHistory r)) a b
            (X.pinConfig q) (⟨l.castSucc,y.1⟩,y.2)) =
          X.liftHistoryStep D q l *ᵥ
            (fun y => fieldBracket (fun r => X.pinFieldMatrix D i (X.pinHistory r))
              a b (X.pinConfig q) (⟨l.succ,y.1⟩,y.2)) +
          pinBracket ((D l).kernel X l) (X.pinProduct D (l+1) i q *ᵥ pinBasis a)
            (X.pinProduct D (l+1) i q *ᵥ pinBasis b) (q l.castSucc) (q l.succ) := he a b
    have hF : F l.castSucc = weighted C (fun a b =>
        X.liftHistoryStep D q l *ᵥ
          (fun y => fieldBracket (fun r => X.pinFieldMatrix D i (X.pinHistory r))
            a b (X.pinConfig q) (⟨l.succ,y.1⟩,y.2)) +
        pinBracket ((D l).kernel X l) (X.pinProduct D (l+1) i q *ᵥ pinBasis a)
          (X.pinProduct D (l+1) i q *ᵥ pinBasis b) (q l.castSucc) (q l.succ)) := by
      unfold F
      congr 1
      funext a b
      exact he' a b
    rw [hF, weighted_add, weighted_mulVec]
    change X.liftHistoryStep D q l *ᵥ F l.succ + _ = _
    congr 1
    funext y
    rw [weighted_apply]
    simp_rw [show ∀ a : LiftLabel (X.Grp i) n,
      X.pinProduct D (l+1) i q *ᵥ pinBasis a =
        fun x => X.pinProduct D (l+1) i q x a from
      fun a => funext (mulVec_basis _ a)]
    exact bracket_push _ _ C _ _ y (step_smooth_left D i hs q l hl)
      (step_smooth_right D i hs q l hl)
  funext z
  rcases z with ⟨⟨l, x⟩, τ⟩
  -- Evaluate the history recurrence at a single history label.
  have hF : weighted C (fieldBracket (fun r => X.pinFieldMatrix D i (X.pinHistory r))
      · · (X.pinConfig q)) (⟨l,x⟩,τ) = F l (x,τ) := by
    simp only [F, weighted_apply]
  rw [hF]
  by_cases hl : l.val ≤ i.val
  · rw [recurrence_sum D q i F K hrec l hl, htop]
    simp [TorusChain.pinField, K, Pi.add_apply, Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    split <;> rfl
  · have hlt : i.val < l.val := by omega
    have hz : F l (x,τ) = 0 := by
      simp only [F, weighted_apply]
      have he (a b : LiftLabel (X.Grp i) n) :=
        bracket_above D i q l hlt a b (x,τ)
      simp_rw [he, mul_zero, sum_const_zero, zero_div]
    rw [hz]
    simp only [TorusChain.pinField, Pi.add_apply, product_above D q hlt, Matrix.zero_mulVec,
      Pi.zero_apply, zero_add, Finset.sum_apply]
    symm
    apply sum_eq_zero
    intro j _
    split
    · change (X.pinProduct D l j q *ᵥ K j) (x,τ) = 0
      rw [product_above D q (show j.val < l.val by omega), Matrix.zero_mulVec]
      rfl
    · rfl

end

end SigmaModel.PinHistoryWedge


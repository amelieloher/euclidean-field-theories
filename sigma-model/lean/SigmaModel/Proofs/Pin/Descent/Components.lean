module

public import SigmaModel.Proofs.Pin.Descent.Product
public import SigmaModel.Proofs.Pin.Descent.Action

/-! Computing the individual level contributions of the divergence, L4313–L4325. -/

@[expose] public section

open scoped Matrix
open Classical

namespace SigmaModel.PinDescent

noncomputable section

variable {X : TorusChain} {n J L : ℕ} [NeZero L]
variable (P : LiftData X n J L) (S : ActionData X n J)

namespace LiftData

def weight (F : X.LocHistory J n → ℝ) (q : X.LocHistory J n) : ℝ :=
  ∑ z : LiftLabel (X.PinSite J) n, X.pinField P.D P.i (pinBasis P.a) q z *
    liftBasisDeriv z (fun r => F (X.pinHistory r)) (X.pinConfig q)

def weightAt (l : Fin (J+1)) (F : X.LocHistory J n → ℝ) (q : X.LocHistory J n) : ℝ :=
  ∑ c, P.coeff l q c * liftBasisDeriv c (fun v => F (Function.update q l v)) (q l)

def coeffDeriv (l : Fin (J+1)) (q : X.LocHistory J n) : ℝ :=
  ∑ c, liftBasisDeriv c (fun v => P.coeff l (Function.update q l v) c) (q l)

theorem sum_labels (f : LiftLabel (X.PinSite J) n → ℝ) :
    ∑ z, f z = ∑ l : Fin (J+1), ∑ c : LiftLabel (X.Grp l) n, f (⟨l, c.1⟩, c.2) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma]

theorem weight_eq_sum (F : X.LocHistory J n → ℝ) (q : X.LocHistory J n) :
    P.weight F q = ∑ l, P.weightAt l F q := by
  unfold weight weightAt
  rw [sum_labels]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro c _
  rw [history_basisDeriv]
  rfl

theorem coeffDeriv_eq_flat (l : Fin (J+1)) (q : X.LocHistory J n) :
    P.coeffDeriv l q = ∑ c : LiftLabel (X.Grp l) n,
      liftBasisDeriv (⟨l, c.1⟩, c.2)
        (fun r => P.coeff l (X.pinHistory r) c) (X.pinConfig q) := by
  unfold coeffDeriv
  apply Finset.sum_congr rfl
  intro c _
  exact (history_basisDeriv q l c (fun v => P.coeff l v c)).symm

theorem coeffDeriv_zero (l : Fin (J+1)) (hl : P.i.val ≤ l.val) (q : X.LocHistory J n) :
    P.coeffDeriv l q = 0 := by
  unfold coeffDeriv
  by_cases he : l = P.i
  · subst l
    simp only [P.coeff_top, basisDeriv_const, Finset.sum_const_zero]
  · have hlt : P.i.val < l.val := by
      have := Fin.val_ne_of_ne he
      omega
    simp only [P.coeff_zero hlt, basisDeriv_const, Finset.sum_const_zero]

theorem weightAt_zero (l : Fin (J+1)) (hl : P.i.val < l.val)
    (F : X.LocHistory J n → ℝ) (q : X.LocHistory J n) : P.weightAt l F q = 0 := by
  simp [weightAt, P.coeff_zero hl]

theorem weightAt_level_same (l : Fin (J+1)) (q : X.LocHistory J n) :
    P.weightAt l (S.level l) q =
      ∑ c, P.coeff l q c * liftBasisDeriv c (X.locAction S.g S.b S.β l) (q l) := by
  unfold weightAt
  simp only [ActionData.level, Function.update_self]

theorem weightAt_level_other (l k : Fin (J+1)) (h : l ≠ k) (q : X.LocHistory J n) :
    P.weightAt l (S.level k) q = 0 := by
  simp only [weightAt, ActionData.level, Function.update_of_ne h.symm,
    basisDeriv_const, mul_zero, Finset.sum_const_zero]

theorem weight_level (l : Fin (J+1)) (q : X.LocHistory J n) :
    P.weight (S.level l) q = P.weightAt l (S.level l) q := by
  rw [weight_eq_sum, Finset.sum_eq_single l]
  · intro k _ h
    exact P.weightAt_level_other S k l h q
  · simp

theorem weightAt_reverse_left (l : Fin J) (q : X.LocHistory J n) :
    P.weightAt l.castSucc (S.reverse l) q =
      ∑ c, P.coeff l q c * liftBasisDeriv c
        (fun v => X.liftReverseAction S.g S.b S.β l v (q l.succ)) (q l.castSucc) := by
  have h : l.succ ≠ l.castSucc := by intro he; have := congrArg Fin.val he; simp at this
  simp only [weightAt, ActionData.reverse, Function.update_self, Function.update_of_ne h]
  rfl

theorem weightAt_reverse_right (l : Fin J) (q : X.LocHistory J n) :
    P.weightAt l.succ (S.reverse l) q =
      ∑ c, P.coeff (l.val+1) q c * liftBasisDeriv c
        (X.liftReverseAction S.g S.b S.β l (q l.castSucc)) (q l.succ) := by
  have h : l.castSucc ≠ l.succ := by intro he; have := congrArg Fin.val he; simp at this
  simp only [weightAt, ActionData.reverse, Function.update_self, Function.update_of_ne h]
  rfl

theorem weightAt_reverse_other (l : Fin J) (k : Fin (J+1)) (h₁ : k ≠ l.castSucc)
    (h₂ : k ≠ l.succ) (q : X.LocHistory J n) : P.weightAt k (S.reverse l) q = 0 := by
  simp only [weightAt, ActionData.reverse, Function.update_of_ne h₁.symm,
    Function.update_of_ne h₂.symm, basisDeriv_const, mul_zero, Finset.sum_const_zero]

theorem weight_reverse (l : Fin J) (q : X.LocHistory J n) :
    P.weight (S.reverse l) q = P.weightAt l.castSucc (S.reverse l) q +
      P.weightAt l.succ (S.reverse l) q := by
  rw [weight_eq_sum]
  have hn : l.castSucc ≠ l.succ := by intro he; have := congrArg Fin.val he; simp at this
  have he (k : Fin (J+1)) : P.weightAt k (S.reverse l) q =
      (if k = l.castSucc then P.weightAt l.castSucc (S.reverse l) q else 0) +
      (if k = l.succ then P.weightAt l.succ (S.reverse l) q else 0) := by
    by_cases h₁ : k = l.castSucc
    · subst k
      simp [hn]
    by_cases h₂ : k = l.succ
    · subst k
      simp [hn.symm]
    simp [h₁, h₂, P.weightAt_reverse_other S l k h₁ h₂ q]
  rw [Finset.sum_congr rfl (fun k _ => he k), Finset.sum_add_distrib]
  simp

theorem coeffDeriv_step (l : Fin J) (hl : l.val < P.i.val) (q : X.LocHistory J n) :
    P.coeffDeriv l.castSucc q =
      ∑ c : LiftLabel (X.Grp l) n, liftBasisDeriv c
        (fun v => ((P.D l).kernel X l v (q l.succ) *ᵥ P.coeff (l.val+1) q) c)
        (q l.castSucc) := by
  unfold coeffDeriv
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  funext v
  rw [P.coeff_step (show l.castSucc.val < P.i.val from hl)]
  simp only [Fin.val_castSucc]
  rw [P.coeff_update (show l.val < l.val+1 by omega) l.castSucc rfl q v]
  simp only [TorusChain.liftHistoryStep, dite_eq_left l.isLt]
  have hne : l.succ ≠ l.castSucc := by intro he; have := congrArg Fin.val he; simp at this
  simp only [Function.update_self, Function.update_of_ne hne]

theorem score_eq (l : Fin J) (hl : l.val < P.i.val) (q : X.LocHistory J n) :
    X.pinScore P.D S.g S.b S.β l P.i q P.a =
      P.weight (S.reverse l) q - P.coeffDeriv l.castSucc q := by
  unfold TorusChain.pinScore TorusChain.liftHistoryError TorusChain.liftError liftJointDiv liftDiv
  change (∑ c, (((P.D l).kernel X l (q l.castSucc) (q l.succ) *ᵥ
      P.coeff (l.val+1) q) c *
      liftBasisDeriv c (fun v => X.liftReverseAction S.g S.b S.β l v (q l.succ))
        (q l.castSucc) -
      liftBasisDeriv c (fun v => ((P.D l).kernel X l v (q l.succ) *ᵥ
        P.coeff (l.val+1) q) c) (q l.castSucc))) + _ = _
  have he : (P.D l).kernel X l (q l.castSucc) (q l.succ) *ᵥ P.coeff (l.val+1) q =
      P.coeff l q := by
    rw [P.coeff_step hl]
    simp only [TorusChain.liftHistoryStep, dite_eq_left l.isLt]
  rw [he, Finset.sum_sub_distrib, P.weight_reverse S, P.weightAt_reverse_left S,
    P.weightAt_reverse_right S, P.coeffDeriv_step l hl]
  unfold coeff
  ring

end LiftData
end
end SigmaModel.PinDescent

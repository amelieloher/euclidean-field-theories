module

public import SigmaModel.Proofs.Pin.Descent.Rotation
public import SigmaModel.Proofs.Cost.LiftOne.Algebra

/-! Lift coefficients and their dependence on the future, L4313–L4325. -/

@[expose] public section

open scoped Matrix
open MeasureTheory

namespace SigmaModel.PinDescent

noncomputable section

variable {X : TorusChain} {n J L : ℕ} [NeZero L]

/-- Fixed lift data and the regularity required on the part of the history used by descent. -/
structure LiftData (X : TorusChain) (n J L : ℕ) [NeZero L] where
  D : ℕ → LiftStepData n L
  i : Fin (J + 1)
  a : LiftLabel (X.Grp i) n
  smooth : ∀ (j : Fin J), j.val < i.val → ∀ a c,
    PinSmooth (fun r : Config (X.PinSite J) n => X.liftHistoryStep D (X.pinHistory r) j a c)

namespace LiftData

variable (P : LiftData X n J L)

def coeff (l : ℕ) (q : X.LocHistory J n) : LiftLabel (X.Grp l) n → ℝ :=
  X.pinProduct P.D l P.i q *ᵥ pinBasis P.a

theorem coeff_top (q : X.LocHistory J n) : P.coeff P.i q = pinBasis P.a := by
  classical
  unfold coeff
  rw [show X.pinProduct P.D P.i P.i q = 1 from by
    unfold TorusChain.pinProduct
    rw [dite_eq_left rfl]
    rfl, Matrix.one_mulVec]

theorem coeff_zero {l : ℕ} (h : P.i.val < l) (q : X.LocHistory J n) :
    P.coeff l q = 0 := by
  classical
  simp [coeff, TorusChain.pinProduct, show l ≠ P.i.val by omega, show ¬ l ≤ P.i.val by omega]

theorem coeff_step {l : ℕ} (h : l < P.i.val) (q : X.LocHistory J n) :
    P.coeff l q = X.liftHistoryStep P.D q l *ᵥ P.coeff (l+1) q := by
  classical
  unfold coeff
  rw [CostLiftOne.pinProduct_first P.D q h, Matrix.mulVec_mulVec]

theorem coeff_smooth (l : ℕ) (c : LiftLabel (X.Grp l) n) :
    PinSmooth (fun r : Config (X.PinSite J) n => P.coeff l (X.pinHistory r) c) := by
  by_cases h : l ≤ P.i.val
  · induction h using Nat.decreasingInduction with
    | self =>
      simp only [P.coeff_top]
      exact smooth_const _
    | of_succ l hl ih =>
      simp only [P.coeff_step hl, Matrix.mulVec, dotProduct]
      exact smooth_sum _ fun a _ => smooth_mul
        (P.smooth ⟨l, by omega⟩ hl c a) (ih a)
  · have hz := P.coeff_zero (l := l) (by omega)
    simp only [hz]
    exact smooth_const _

theorem coeff_depends (l : ℕ) :
    DependsOn (P.coeff l) {k | l ≤ k.val} := by
  classical
  by_cases h : l ≤ P.i.val
  · induction h using Nat.decreasingInduction with
    | self =>
      intro q q' _
      rw [P.coeff_top, P.coeff_top]
    | of_succ l hl ih =>
      intro q q' he
      rw [P.coeff_step hl, P.coeff_step hl]
      have ht : P.coeff (l+1) q = P.coeff (l+1) q' :=
        ih (fun j hj => he j (by change l ≤ j.val; exact Nat.le_trans (by omega) hj))
      rw [ht]
      let j : Fin J := ⟨l, by omega⟩
      have hstep : X.liftHistoryStep P.D q l = X.liftHistoryStep P.D q' l := by
        have hj : l < J := by omega
        simp only [TorusChain.liftHistoryStep, dite_eq_left hj]
        change (P.D l).kernel X l (q j.castSucc) (q j.succ) =
          (P.D l).kernel X l (q' j.castSucc) (q' j.succ)
        rw [he j.castSucc (by simp [j]), he j.succ (by simp [j])]
      rw [hstep]
  · intro q q' _
    rw [P.coeff_zero (by omega), P.coeff_zero (by omega)]

theorem coeff_update {l k : ℕ} (h : k < l) (j : Fin (J+1)) (hj : j.val = k)
    (q : X.LocHistory J n) (v : Config (X.Grp j) n) :
    P.coeff l (Function.update q j v) = P.coeff l q := by
  classical
  apply P.coeff_depends l
  intro z hz
  exact Function.update_of_ne (by intro e; subst z; change l ≤ j.val at hz; omega) _ _

end LiftData
end
end SigmaModel.PinDescent

module

public import SigmaModel.Proofs.Pin.HistoryWedge.HistoryCalculus

/-! Iteration of the history bracket recurrence (L4357–L4368). -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryWedge

noncomputable section

variable {X : TorusChain} {n L J : ℕ} [NeZero L]

/-- Solve a backward inhomogeneous recurrence of rotation arrays. -/
theorem recurrence_sum (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    (i : Fin (J + 1)) (F : (l : Fin (J + 1)) → LiftLabel (X.Grp l) n → ℝ)
    (K : (l : Fin J) → LiftLabel (X.Grp l) n → ℝ)
    (hF : ∀ l : Fin J, l.val < i.val →
      F l.castSucc = X.liftHistoryStep D q l *ᵥ F l.succ + K l)
    (l : Fin (J + 1)) (hl : l.val ≤ i.val) :
    F l = X.pinProduct D l i q *ᵥ F i +
      ∑ j : Fin J, if j.val < i.val then X.pinProduct D l j q *ᵥ K j else 0 := by
  classical
  have haux (m : ℕ) (l : Fin (J + 1)) (hl : l.val ≤ i.val) (he : i.val - l.val = m) :
      F l = X.pinProduct D l i q *ᵥ F i +
        ∑ j : Fin J, if j.val < i.val then X.pinProduct D l j q *ᵥ K j else 0 := by
    induction m generalizing l with
    | zero =>
      have e : l = i := Fin.ext (by omega)
      subst l
      rw [product_self, Matrix.one_mulVec]
      have hz (j : Fin J) :
          (if j.val < i.val then X.pinProduct D i j q *ᵥ K j else 0) = 0 := by
        split
        · rw [product_above D q (by assumption), Matrix.zero_mulVec]
        · rfl
      simp_rw [hz]
      simp
    | succ m ih =>
      have hlt : l.val < i.val := by omega
      let k : Fin J := ⟨l.val, by omega⟩
      have hkv : k.val = l.val := rfl
      have hks : k.succ.val = l.val + 1 := rfl
      have h := hF k hlt
      change F l = _ at h
      rw [h, ih k.succ (by omega) (by omega), Matrix.mulVec_add, Matrix.mulVec_sum,
        Matrix.mulVec_mulVec]
      rw [CostLiftTwo.pinProduct_first D q hlt]
      rw [add_assoc]
      congr 1
      have hstep (j : Fin J) :
          (if j.val < i.val then X.pinProduct D l j q *ᵥ K j else 0) =
            X.liftHistoryStep D q k *ᵥ
              (if j.val < i.val then X.pinProduct D k.succ j q *ᵥ K j else 0) +
            (if j = k then K k else 0) := by
        by_cases hj : j.val < i.val
        · rw [ite_eq_left hj, ite_eq_left hj]
          rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
          · have hne : j ≠ k := fun e => (ne_of_lt hjk) (congrArg Fin.val e)
            rw [ite_eq_right hne, product_above D q (show j.val < l.val from hjk),
              product_above D q (show j.val < k.succ.val by omega)]
            simp
          · have e : j = k := Fin.ext hjk
            subst j
            rw [product_above D q (show k.val < k.succ.val by omega)]
            change X.pinProduct D k.val k.val q *ᵥ K k = _
            simp [product_self]
          · have hne : j ≠ k := fun e => (ne_of_gt hjk) (congrArg Fin.val e)
            rw [ite_eq_right hne, add_zero, CostLiftTwo.pinProduct_first D q
              (show l.val < j.val from hjk), Matrix.mulVec_mulVec]
            rfl
        · have hne : j ≠ k := fun e => hj (e ▸ hlt)
          simp [hj, hne]
      simp_rw [hstep]
      rw [sum_add_distrib]
      simp
  exact haux _ l hl rfl

end

end SigmaModel.PinHistoryWedge

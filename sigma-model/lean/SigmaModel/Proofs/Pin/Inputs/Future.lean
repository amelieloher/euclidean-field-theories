module

public import SigmaModel.Statements.Pin.Primitive

/-! Future dependence of the explicit primitive arrays (L4601–L4618, L4696). -/

public section

namespace SigmaModel.PinInputs

open scoped Matrix

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

private theorem recursion_depends (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (hA : DependsOn A {l | k.val ≤ l.val}) (d : ℕ) :
    DependsOn (fun q => X.pinRecursion R.lift R.order R.transport R.grid R.strength R.beta
      k (A q) q d) {l | k.val - d ≤ l.val} := by
  induction d with
  | zero =>
    intro q r hqr
    simp only [TorusChain.pinRecursion]
    rw [hA (by simpa using hqr)]
  | succ d ih =>
    intro q r hqr
    by_cases hd : d < k.val
    · have he := ih (fun l hl => hqr l (by
        change k.val - (d + 1) ≤ l.val
        change k.val - d ≤ l.val at hl
        omega))
      have hchild : q (Fin.castSucc (⟨k.val - (d+1), by omega⟩ : Fin J)) =
          r (Fin.castSucc (⟨k.val - (d+1), by omega⟩ : Fin J)) :=
        hqr _ (by change k.val - (d+1) ≤ k.val - (d+1); omega)
      have hparent : q (Fin.succ (⟨k.val - (d+1), by omega⟩ : Fin J)) =
          r (Fin.succ (⟨k.val - (d+1), by omega⟩ : Fin J)) :=
        hqr _ (by change k.val - (d+1) ≤ k.val - (d+1) + 1; omega)
      simp only [TorusChain.pinRecursion, dite_eq_left hd, he, hchild, hparent]
    · simp only [TorusChain.pinRecursion, dite_eq_right hd]

theorem atLevel_depends (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (hA : DependsOn A {l | k.val ≤ l.val}) (i : ℕ) :
    DependsOn (R.atLevel X k A i) {l | i ≤ l.val} := by
  intro q r hqr
  by_cases hi : i ≤ k.val
  · have he := recursion_depends R k A hA (k.val - i)
      (fun l hl => hqr l (by
        change k.val - (k.val - i) ≤ l.val at hl
        change i ≤ l.val
        omega))
    simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_left hi, he]
  · simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_right hi]

theorem tensor_depends (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (hA : DependsOn A {l | k.val ≤ l.val}) (i : Fin J) :
    DependsOn (R.tensor X k A i) {l | i.val ≤ l.val} := by
  intro q r hqr
  have h1 := hqr i.castSucc (by simp)
  have h2 := hqr i.succ (by change i.val ≤ i.val + 1; omega)
  have h3 := atLevel_depends R k A hA (i.val + 1)
    (fun l hl => hqr l (by
      change i.val + 1 ≤ l.val at hl
      change i.val ≤ l.val
      omega))
  simp only [PinRun.tensor, TorusChain.pinLocalAt, h1, h2, h3]

theorem stepError_depends (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (hA : DependsOn A {l | k.val ≤ l.val}) (i : Fin J) :
    DependsOn (R.stepError X k A i) {l | i.val ≤ l.val} := by
  intro q r hqr
  have h1 := hqr i.castSucc (by simp)
  have h2 := hqr i.succ (by change i.val ≤ i.val + 1; omega)
  have h3 := atLevel_depends R k A hA (i.val + 1)
    (fun l hl => hqr l (by
      change i.val + 1 ≤ l.val at hl
      change i.val ≤ l.val
      omega))
  have h4 := atLevel_depends R k A hA i.val hqr
  simp only [PinRun.stepError, TorusChain.pinStepError, h1, h2, h3, h4]

private theorem step_depends (D : ℕ → LiftStepData n L) (i : ℕ) :
    DependsOn (fun q : X.LocHistory J n => X.liftHistoryStep D q i) {l | i ≤ l.val} := by
  intro q r hqr
  by_cases hi : i < J
  · have h1 := hqr (Fin.castSucc (⟨i, hi⟩ : Fin J)) (by simp)
    have h2 := hqr (Fin.succ (⟨i, hi⟩ : Fin J)) (by change i ≤ i+1; omega)
    simp only [TorusChain.liftHistoryStep, dite_eq_left hi, h1, h2]
  · simp only [TorusChain.liftHistoryStep, dite_eq_right hi]

private theorem product_depends (D : ℕ → LiftStepData n L) (i m : ℕ) :
    DependsOn (fun q : X.LocHistory J n => X.liftHistoryProduct D i m q)
      {l | i ≤ l.val} := by
  induction m with
  | zero =>
    intro q r _
    simp [TorusChain.liftHistoryProduct, TorusChain.liftProduct]
  | succ m ih =>
    intro q r hqr
    have h1 := ih hqr
    have h2 := step_depends D (i + m) (fun l hl => hqr l (by
      change i + m ≤ l.val at hl
      change i ≤ l.val
      omega))
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct] at h1 ⊢
    dsimp only at h2
    rw [h1, h2]

theorem pinProduct_depends (D : ℕ → LiftStepData n L) (i j : ℕ) :
    DependsOn (fun q : X.LocHistory J n => X.pinProduct D i j q) {l | i ≤ l.val} := by
  intro q r hqr
  by_cases hij : i = j
  · simp only [TorusChain.pinProduct, dite_eq_left hij]
  · by_cases hle : i ≤ j
    · simp only [TorusChain.pinProduct, dite_eq_right hij, dite_eq_left hle,
        product_depends D i (j-i) hqr]
    · simp only [TorusChain.pinProduct, dite_eq_right hij, dite_eq_right hle]

theorem pinScore_depends (R : PinRun n L) (i : Fin J) (j : ℕ) (a : LiftLabel (X.Grp j) n) :
    DependsOn (fun q : X.LocHistory J n => X.pinScore R.lift R.grid R.strength R.beta i j q a)
      {l | i.val ≤ l.val} := by
  intro q r hqr
  have h1 := hqr i.castSucc (by simp)
  have h2 := hqr i.succ (by change i.val ≤ i.val + 1; omega)
  have h3 := pinProduct_depends R.lift (i.val + 1) j (fun l hl => hqr l (by
    change i.val + 1 ≤ l.val at hl
    change i.val ≤ l.val
    omega))
  simp only [TorusChain.pinScore, TorusChain.liftHistoryError, h1, h2, h3]

theorem error_depends (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (hA : DependsOn A {l | k.val ≤ l.val}) (i : Fin J) :
    DependsOn (R.error X k A i) {l | i.val ≤ l.val} := by
  classical
  intro q r hqr
  unfold PinRun.error TorusChain.pinError
  rw [stepError_depends R k A hA i hqr]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i hj
    have h1 := pinProduct_depends R.lift i.val j.val hqr
    have h2 := tensor_depends R k A hA j (fun l hl => hqr l (by
      change j.val ≤ l.val at hl
      change i.val ≤ l.val
      omega))
    have h3 : X.pinScore R.lift R.grid R.strength R.beta i j q =
        X.pinScore R.lift R.grid R.strength R.beta i j r := by
      funext a
      exact pinScore_depends R i j a hqr
    dsimp only at h1 ⊢
    rw [h1, h2, h3]
  · rfl

end SigmaModel.PinInputs


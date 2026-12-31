module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Cost.LiftTwo.Algebra

/-! Product and score algebra in L4694–L4697 of PinPrimitiveIdentity. -/

public section

open scoped Matrix
namespace SigmaModel.PinIdentity

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

/-- Products of lift matrices compose at any intermediate absolute level. -/
theorem product_trans (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    X.pinProduct D a b q * X.pinProduct D b c q = X.pinProduct D a c q := by
  classical
  induction h : b - a generalizing a with
  | zero =>
    have e : a = b := by omega
    subst a
    have he : X.pinProduct D b b q = 1 := by
      rw [TorusChain.pinProduct, dite_eq_left rfl]
      rfl
    rw [he, Matrix.one_mul]
  | succ d ih =>
    have hlt : a < b := by omega
    rw [CostLiftTwo.pinProduct_first D q hlt,
      CostLiftTwo.pinProduct_first D q (show a < c by omega), Matrix.mul_assoc]
    rw [ih (by omega) (by omega)]

/-- Contracting the total history score equals the sum of the individual contractions. -/
theorem insert_totalScore (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    (s : ℕ → ℝ) (β : ℝ) (q : X.LocHistory J n) (i : ℕ)
    (C : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ) :
    pinInsert (X.pinTotalScore D g s β i q) C =
      ∑ l : Fin J, if l.val < i then pinInsert (X.pinScore D g s β l i q) C else 0 := by
  classical
  funext a
  simp only [pinInsert, TorusChain.pinTotalScore, Finset.sum_mul, Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l.val < i <;> simp [hl, pinInsert]

/-- Moving each earlier-level score contraction to its own level (L4696). -/
theorem score_redistribution (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n) :
    (∑ i : Fin J, if i.val < k.val then
      X.pinProduct R.lift 0 i q *ᵥ (R.stepError X k A i q -
        pinInsert (X.pinTotalScore R.lift R.grid R.strength R.beta i q)
          (R.tensor X k A i q)) else 0) =
    ∑ l : Fin J, if l.val < k.val then
      X.pinProduct R.lift 0 l q *ᵥ R.error X k A l q else 0 := by
  classical
  let ξ (i : Fin J) := X.pinProduct R.lift 0 i q *ᵥ R.stepError X k A i q
  let H (l i : Fin J) := X.pinProduct R.lift 0 i q *ᵥ
    pinInsert (X.pinScore R.lift R.grid R.strength R.beta l i q) (R.tensor X k A i q)
  have hleft (i : Fin J) :
      (if i.val < k.val then X.pinProduct R.lift 0 i q *ᵥ (R.stepError X k A i q -
        pinInsert (X.pinTotalScore R.lift R.grid R.strength R.beta i q)
          (R.tensor X k A i q)) else 0) =
      (if i.val < k.val then ξ i else 0) -
        ∑ l : Fin J, if l.val < i.val ∧ i.val < k.val then H l i else 0 := by
    by_cases hi : i.val < k.val
    · simp only [hi, ite_true, and_true, insert_totalScore, Matrix.mulVec_sub,
        Matrix.mulVec_sum, ξ, H]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      split <;> simp
    · simp [hi]
  have hright (l : Fin J) :
      (if l.val < k.val then X.pinProduct R.lift 0 l q *ᵥ R.error X k A l q else 0) =
      (if l.val < k.val then ξ l else 0) -
        ∑ i : Fin J, if l.val < i.val ∧ i.val < k.val then H l i else 0 := by
    by_cases hl : l.val < k.val
    · simp only [hl, ite_true, PinRun.error, TorusChain.pinError, Matrix.mulVec_sub,
        Matrix.mulVec_sum, ξ, H]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [Matrix.mulVec_mulVec, product_trans R.lift q (Nat.zero_le _) hi.1.le]
      · simp
    · have h (i : Fin J) : ¬ (l < i ∧ i.val < k.val) := by omega
      simp [hl, h]
  simp_rw [hleft, hright, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i l : Fin J) => if l.val < i.val ∧ i.val < k.val then H l i else 0)]

end SigmaModel.PinIdentity

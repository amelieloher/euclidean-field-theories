module

public import SigmaModel.Statements.Pin.Primitive

/-! Algebraic support and alternation of the new and transported tensors (L4604, L4699). -/

public section

namespace SigmaModel.PinInputs

open scoped Matrix

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i order : ℕ}

theorem pinLocal_alternating (hD : PinPatchCoefficients D order X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (T : Matrix (LiftLabel (X.Grp (i + 1)) n) (LiftLabel (X.Grp (i + 1)) n) ℝ) :
    PinAlternating (D.pinLocal order X i q V h T) := by
  intro x y
  simp only [LiftStepData.pinLocal, Matrix.of_apply]
  have h1 : (∑ a, h a * D.pinLocalTensor order X i q V (.inl a) x y) =
      -(∑ a, h a * D.pinLocalTensor order X i q V (.inl a) y x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [(hD (.inl a)).1 q V |>.1 x y, mul_neg]
  have h2 : (∑ a, ∑ b, T a b * D.pinLocalTensor order X i q V (.inr (a,b)) x y) =
      -(∑ a, ∑ b, T a b * D.pinLocalTensor order X i q V (.inr (a,b)) y x) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [(hD (.inr (a,b))).1 q V |>.1 x y, mul_neg]
  rw [h1, h2]
  ring

theorem pinLocal_range (hD : PinPatchCoefficients D order X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (T : Matrix (LiftLabel (X.Grp (i + 1)) n) (LiftLabel (X.Grp (i + 1)) n) ℝ)
    (x y : LiftLabel (X.Grp i) n)
    (hxy : Real.log D.strength ^ 13 < (X.per i).dist x.1 y.1) :
    D.pinLocal order X i q V h T x y = 0 := by
  simp only [LiftStepData.pinLocal, Matrix.of_apply,
    fun a => (hD (.inl a)).2 x y |>.2.1 q V hxy,
    fun a b => (hD (.inr (a,b))).2 x y |>.2.1 q V hxy,
    mul_zero, Finset.sum_const_zero, zero_div, add_zero]

/-- Every nonzero new tensor entry reads a nonzero outgoing coefficient near its first site. -/
theorem pinLocal_source (hD : PinPatchCoefficients D order X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (T : Matrix (LiftLabel (X.Grp (i + 1)) n) (LiftLabel (X.Grp (i + 1)) n) ℝ)
    (x y : LiftLabel (X.Grp i) n)
    (hne : D.pinLocal order X i q V h T x y ≠ 0) :
    (∃ a, h a ≠ 0 ∧ X.liftParentDist D.grid i x.1 a.1 ≤ Real.log D.strength ^ 22) ∨
    ∃ a b, T a b ≠ 0 ∧
      max (X.liftParentDist D.grid i x.1 a.1) (X.liftParentDist D.grid i x.1 b.1) ≤
        Real.log D.strength ^ 22 := by
  classical
  by_contra hcontra
  push Not at hcontra
  apply hne
  unfold LiftStepData.pinLocal
  simp only [Matrix.of_apply]
  have h1 : (∑ a, h a * D.pinLocalTensor order X i q V (.inl a) x y) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : h a = 0
    · simp [ha]
    · rw [(hD (.inl a)).2 x y |>.2.2.1 q V (hcontra.1 a ha), mul_zero]
  have h2 : (∑ a, ∑ b, T a b * D.pinLocalTensor order X i q V (.inr (a,b)) x y) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : T a b = 0
    · simp [hab]
    · rw [(hD (.inr (a,b))).2 x y |>.2.2.1 q V (hcontra.2 a b hab), mul_zero]
  rw [h1, h2]
  norm_num

theorem liftTensor_alternating {I Y : Type*} [Fintype Y]
    (U : Matrix I Y ℝ) (T : Matrix Y Y ℝ) (hT : PinAlternating T) :
    PinAlternating (liftTensor U T) := by
  have ht : Tᵀ = -T := by
    ext a b
    exact hT b a
  have he : (liftTensor U T)ᵀ = -(liftTensor U T) := by
    simp only [liftTensor, Matrix.transpose_mul, Matrix.transpose_transpose, ht,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  intro a b
  exact congrFun (congrFun he b) a

end SigmaModel.PinInputs

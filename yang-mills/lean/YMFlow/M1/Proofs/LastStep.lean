module

public import YMFlow.M1.Statements.Volume
public import Mathlib.Algebra.QuadraticDiscriminant
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc03

public section

open MeasureTheory

namespace YMFlow.M1.LastStep

variable {N : ℕ}

/-! ## Cauchy–Schwarz for a positive symmetric form on a set closed under the vector operations -/

/-! ## The positive algebra -/

/-! ## The reflection `x₄ ↦ -x₄` -/

/-! ## Membership in the positive algebra and local observables -/

/-! ## The forms -/

variable {μ : ProbabilityMeasure (Field ℤ (SU N))}

/-! ## Step 4 of the note -/

/-! ## The final estimate -/

/-- Statement 9.6. -/
theorem proof : ∀ (N : ℕ), _root_.YMFlow.LastStep.Stmt N := by
  intro N
  unfold _root_.YMFlow.LastStep.Stmt
  intro μ hP h hh H hc hg hY hb h0 c' hc' hcc
  obtain ⟨Y, hYe, hd⟩ := hY
  have hc4 : c' ≤ 4 := hcc.trans ((le_abs_self _).trans
    (Lib.Misc.integral_abs_le_four μ _ fun U => Lib.Misc.abs_mul_le_four (hb _) (hb _)))
  refine ⟨hc4, fun X hX hXle => ?_⟩
  intro _ a ha
  by_contra hno
  have hr0 : 0 ≤ max a 0 := le_max_right _ _
  have hr : max a 0 < Real.exp (-1 / X) := max_lt ha (Real.exp_pos _)
  have hle := Lib.Misc.contra hP h hh hc hg hYe hd hb h0 hc' hcc hr0 fun K hK hKc => Lib.Misc.step1 hP hno hK hKc
  exact Lib.Misc.final_numeric hh hc' hc4 hX hXle hr0 hr hle

end YMFlow.M1.LastStep

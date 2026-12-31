import YMFlowBridge.Statements.Flow
import YM.Progress.DIRECTED_RECIPE.Selected

/-!
# Proof of T8

The positivity (`push_strict`), the continuity (`continuous_push`) and the mass (`StepData.push_integral`) are lemmas
of OpenAI's library.
-/

namespace Bridge.T8

open YM YM.RG MeasureTheory

theorem proof : T8.Stmt := by
  intro Gg c f S hb γ Fn hp hi
  exact ⟨YM.Progress.DirectedRecipe.push_strict S γ hb hp hi,
    YM.Progress.DirectedRecipe.continuous_push S γ hb Fn hi,
    StepData.push_integral (S.isKernel hb γ) Fn hi⟩

end Bridge.T8

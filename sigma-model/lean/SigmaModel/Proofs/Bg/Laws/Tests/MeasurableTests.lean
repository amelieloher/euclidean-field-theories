module

public import SigmaModel.Statements.Bg.Laws.MeasurableTests

/-!
# `MeasurableTests.Stmt`

A common countable test family for L4753 and L7503–L7512.

-/

public section

open TopologicalSpace

namespace SigmaModel.Bg

theorem MeasurableTests.proof : MeasurableTests.Stmt := by
  intro Ω T _ _ _ W score hm hc
  obtain ⟨D, hDc, hDW, hD⟩ := TopologicalSpace.exists_countable_dense_subset W
  have heq (η : Ω) : (⨆ a ∈ W, (score η a : EReal)) = ⨆ a ∈ D, (score η a : EReal) := by
    refine le_antisymm (iSup₂_le fun a ha => ?_) (biSup_mono fun a ha => hDW ha)
    have hca : ContinuousWithinAt (fun b => (score η b : EReal)) D a :=
      continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt ((hc η a ha).mono hDW)
    exact ContinuousWithinAt.closure_le (hD ha) hca continuousWithinAt_const
      (fun b hb => le_iSup₂ (f := fun b (_ : b ∈ D) => (score η b : EReal)) b hb)
  refine ⟨D, hDW, hDc, heq, ?_⟩
  simp_rw [heq]
  exact Measurable.biSup D hDc fun a ha => measurable_coe_real_ereal.comp (hm a (hDW ha))

end SigmaModel.Bg

module

public import SigmaModel.Statements.Compact.Profiles
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # CompactPassProfileExists (P2:L895–905, L1099)
-/

public section

namespace SigmaModel
open Compact

theorem CompactPassProfileExists.proof : CompactPassProfileExists.Stmt := by
  intro a b hab
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨⟨fun t => Real.smoothTransition ((b - t) / (b - a)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · intro s t hst
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hba.le)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le ((one_le_div hba).mpr (by linarith))
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
  · intro t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end SigmaModel

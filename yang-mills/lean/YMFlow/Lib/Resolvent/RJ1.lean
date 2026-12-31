module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import YMFlow.Paper.Defs.AppBLat

/-!
# YMFlow.Lib.Resolvent.RJ1

Library subject `Resolvent`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Kernels.Symm`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open Set Complex
open scoped ContDiff
variable {N : ℕ} {χ : ℝ → ℝ}

lemma exists_isCutoff : ∃ χ : ℝ → ℝ, IsCutoff χ := by
  refine ⟨fun s => Real.smoothTransition (2 - s), ?_, fun s _ => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun s _ hs => Real.smoothTransition.one_of_one_le (by linarith),
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

end YMFlow.Lib.Resolvent

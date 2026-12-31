module

public import SigmaModel.Defs.Gradient

/-!
# Constants in the closed gradient graph (P2:L6351)

Adapted from
Model/Heat/Semigroup.lean.
-/

public section

open MeasureTheory

namespace SigmaModel.RelaxGap

/-- The gradient of any constant in a finite law is zero. -/
theorem const_mem_graph {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} [IsFiniteMeasure μ] (c : ℂ) :
    WithLp.toLp 2 (Lp.const 2 μ c, (0 : FormL2 μ)) ∈ gradGraph μ := by
  classical
  let F : LocalFun ι n := ⟨∅, fun _ => c, contDiff_const⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨F, Lp.coeFn_const .., (Lp.coeFn_zero _ _ _).trans ?_⟩
  exact Filter.Eventually.of_forall fun z => by
    ext i
    simp [F, LocalFun.grad, LocalFun.ambGrad]

end SigmaModel.RelaxGap

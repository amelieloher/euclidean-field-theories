module

public import SigmaModel.Statements.Prob.Kernels
public import SigmaModel.Statements.Prob.Graph

/-!
# Assembly of the generic probability reductions
P2:L1866–1876 (b.hist.kernels), L5697–5699 (b.tilt.graphcount).
The main paper theorems are assembled using these facts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

universe u v

namespace SigmaModel

/-- The inverse density has a probability kernel at every allowed endpoint. -/
theorem prob_joint_density_assembly (hN : ProbNormalizeKernel.Stmt.{u,v})
    (hD : ProbDensityDisintegration.Stmt.{u,v})
    {A : Type u} {X : Type v} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (w : A → X → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (h0 : ∀ a, (ν.withDensity (w a)) Set.univ ≠ 0)
    (hfin : ∀ a, (ν.withDensity (w a)) Set.univ ≠ ∞) :
    ∃ K : Kernel A X, IsMarkovKernel K ∧
      (∀ a, K a = normalize (ν.withDensity (w a))) ∧
      (μ.prod ν).withDensity (Function.uncurry w) =
        (μ.withDensity fun a => ∫⁻ x, w a x ∂ν) ⊗ₘ K := by
  obtain ⟨K, hK, hEq⟩ := hN A X ν w hw h0 hfin
  let := hK
  exact ⟨K, hK, hEq, hD A X μ ν w K hw h0 hfin hEq⟩

end SigmaModel

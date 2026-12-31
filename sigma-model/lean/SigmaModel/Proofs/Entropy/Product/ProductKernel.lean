module

public import SigmaModel.Statements.Entropy.Relative
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Finite products of Markov kernels

EntropyProductKernel, P2:L5322–5323 and P2:L5763.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel

theorem EntropyProductKernel.proof : EntropyProductKernel.Stmt := by
  intro W I _ _ X _ η _
  classical
  let m : W → Measure (∀ i, X i) := fun w => Measure.pi (fun i => η i w)
  let (w : W) : IsProbabilityMeasure (m w) := Measure.pi.instIsProbabilityMeasure _
  have hm : Measurable m := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_eq_pi (C := fun i => {s : Set (X i) | MeasurableSet s})
        (fun _ => MeasurableSpace.generateFrom_measurableSet)
        (fun _ => isCountablySpanning_measurableSet)).symm
      (IsPiSystem.pi (fun _ => MeasurableSpace.isPiSystem_measurableSet)) ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at hs
    change Measurable (fun w => Measure.pi (fun i => η i w) (univ.pi s))
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (η i).measurable_coe (hs i)
  let π : Kernel W (∀ i, X i) := ⟨m, hm⟩
  exact ⟨π, ⟨fun w => inferInstanceAs (IsProbabilityMeasure (m w))⟩, fun _ => rfl⟩

end SigmaModel

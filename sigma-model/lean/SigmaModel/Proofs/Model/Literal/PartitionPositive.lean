module

public import SigmaModel.Statements.Model.Literal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! PartitionPositive. The Gibbs weight is integrable and its integral is positive (L280–L284). -/

public section

open MeasureTheory

namespace SigmaModel

theorem PartitionPositive.proof : PartitionPositive.Stmt := by
  intro n hn β t w _ _
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  have : IsProbabilityMeasure (productUnif (Site t w) n) := by
    unfold productUnif
    infer_instance
  have hc : Continuous fun q : Config (Site t w) n => Real.exp (-torusEnergy β q) :=
    Real.continuous_exp.comp (continuous_energyOn β Finset.univ).neg
  have hi : Integrable (fun q => Real.exp (-torusEnergy β q)) (productUnif (Site t w) n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨hi, integral_exp_pos hi⟩

end SigmaModel

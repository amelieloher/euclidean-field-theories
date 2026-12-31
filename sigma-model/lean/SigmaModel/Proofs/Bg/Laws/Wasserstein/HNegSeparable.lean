module

public import SigmaModel.Statements.Bg.Laws.PathCalculus
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Separability of the Sobolev space

Proves `HNegSeparable.Stmt` for the Sobolev path setting of L8245–L8249 and L8293–L8304.



-/

public section

open scoped ENNReal

namespace SigmaModel.Bg

theorem HNegSeparable.proof : HNegSeparable.Stmt := by
  intro n ε
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let toLp := BesselPotentialSpace.toLpₗᵢ E2 (EuclideanSpace ℂ (Fin n)) (-ε) 2
  exact toLp.toHomeomorph.secondCountableTopology

end SigmaModel.Bg

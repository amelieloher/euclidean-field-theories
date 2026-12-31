module

public import SigmaModel.Statements.Range.Spectral
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Range.Orbit.GraphOrbit

/-!
# RelaxHeatOrbit
Positive-time gradient heat orbit, P2:L837, L6589.
-/

public section

open MeasureTheory

namespace SigmaModel

theorem RelaxHeatOrbit.proof : RelaxHeatOrbit.Stmt := by
  intro ι _ _ _ n μ hG f
  obtain ⟨P, hP, _, hheat⟩ := ModelHeatCalculus.proof μ hG
  obtain ⟨U, hc, hU⟩ := RangeOrbit.exists_continuous_heat_gradient hP f
  exact ⟨U, hc, fun t ht => hheat t ▸ hU t ht⟩

end SigmaModel

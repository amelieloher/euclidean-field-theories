module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import SigmaModel.Defs.Density

/-!
# u.model.series

Absolute convergence for the edge convolution and the folded polynomial energy.
Used by the regular density and restoration (L1032–L1039, L1063–L1072, L1083–L1088).
The row constant C is from StepGeometry.IsValid. The coefficient constant C is from
CoefBound at the supplied rates. Neither depends on the field or the spin configuration.

-/

@[expose] public section

namespace SigmaModel

universe v

/-- The absolute row bound applies to bounded fields in any complete real normed space,
including complex-valued fields. For spin differences the bound on the input is two. -/
def StepGeometrySeries.Stmt : Prop :=
  ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (G : StepGeometry) (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (C : ℝ), G.IsValid φ L C →
    ∀ (i : ℕ) (e : Bond 0) (g : Bond 0 → V) (B : ℝ), (∀ f, ‖g f‖ ≤ B) →
      Summable (fun y : Site 0 0 => ∑ ν, ‖G.edge i y e.2 ν • g (e.1 + y, ν)‖) ∧
      Summable (fun y : Site 0 0 => ∑ ν, G.edge i y e.2 ν • g (e.1 + y, ν))

open Classical in
/-- The absolute bound includes both the square average and the compensation in degree two.
The strength power and the sum over torus anchors in polySum are outside this series. -/
def PolySumSeries.Stmt : Prop :=
  ∀ (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (C : ℝ), CoefBound a σ C →
    ∀ (n w : ℕ) [NeZero w] (q : Config (Site w w) n) (u : ℝ) (o : Site w w),
    ∀ p ∈ polyOrders,
      let term := fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
        a p.1 p.2 r * if IsShort u (polyGraph r (liftSite o)) (unfold q)
          then polyTerm r (liftSite o) (unfold q) else 0
      Summable (fun r => |term r|) ∧ Summable term

end SigmaModel

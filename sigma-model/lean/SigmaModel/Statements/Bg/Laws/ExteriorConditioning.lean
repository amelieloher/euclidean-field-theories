module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# b.exterior-conditioning

User t.pin.primitive/identity, L4587 and L4685–L4710.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace

namespace SigmaModel.Bg

/-- Localize a weak adjoint equation to almost every fibre on a common test graph.
The two fields are the two-form and corrected velocity in L4691–L4710; their global
`MemLp` hypotheses are the square integrability there. The set of continuous pairs
is supplied by the smooth graph core for `d_Q` at L224–L241. L4710 tests the
global equation with smooth exterior weights. Uniform approximation by smooth
cylinder polynomials permits continuous exterior weights since the pairings are
integrable. The identity on the common graph core extends to the closed graph
and gives the conditional adjoint witness.
The joint law is the exterior measure followed by the explicit Gibbs kernel. -/
def ExteriorConditioning.Stmt : Prop :=
  ∀ (Ω X 𝕜 E F : Type*)
    [TopologicalSpace Ω] [CompactSpace Ω] [MetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [SecondCountableTopology F]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (κ : Kernel Ω X) [IsMarkovKernel κ]
    (U : Ω × X → E) (V : Ω × X → F)
    (W : Set (C(X, E) × C(X, F))),
    MemLp U 2 (ν ⊗ₘ κ) → MemLp V 2 (ν ⊗ₘ κ) →
    (∀ a ∈ W, ∀ weight : C(Ω, ℝ),
      (∫ p, (weight p.1 : ℝ) • ⟪U p, a.1 p.2⟫_𝕜 ∂(ν ⊗ₘ κ)) =
      (∫ p, (weight p.1 : ℝ) • ⟪V p, a.2 p.2⟫_𝕜 ∂(ν ⊗ₘ κ))) →
    ∀ᵐ η ∂ν, MemLp (fun x => U (η, x)) 2 (κ η) ∧ MemLp (fun x => V (η, x)) 2 (κ η) ∧
      ∀ a ∈ W, (∫ x, ⟪U (η, x), a.1 x⟫_𝕜 ∂κ η) =
        (∫ x, ⟪V (η, x), a.2 x⟫_𝕜 ∂κ η)

end SigmaModel.Bg

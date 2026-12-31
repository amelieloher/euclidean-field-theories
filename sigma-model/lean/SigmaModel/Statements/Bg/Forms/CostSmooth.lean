module

public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# b.cost-smooth

The conditional minimum at a positive penalty is a smooth positive function of the exterior spins,
invariant under simultaneous rotations (paper, L5862–L5877). User: e.scr.hole, where the cost
`β Z_j(Q)` of a square is the weight `J` on the outer neighbours of the square.

The graph space does not depend on the parameter, up to an equivalent norm. The minimum is
`⟨ℓ_θ, A_θ⁻¹ ℓ_θ⟩` for a bounded coercive operator `A_θ` on this space which is smooth in the
operator norm, and inversion is smooth (`contDiffAt_ringInverse`).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Bg

open FormCalc

/-- Smooth dependence of the minimum on a parameter in the energy and in the source. -/
def MinimumSmooth.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (Θ : Type) [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] (U : Θ → (ι → Amb n) → ℝ)
    (C : Θ → Idx ι n p → (ι → Amb n) → 𝕜) (w : ι → ℝ),
    ContDiff ℝ ∞ (fun z : Θ × (ι → Amb n) => U z.1 z.2) →
    (∀ I, ContDiff ℝ ∞ fun z : Θ × (ι → Amb n) => C z.1 I z.2) →
    ContDiff ℝ ∞ fun θ => ‖minPair (extGraph 𝕜 (expLaw (U θ)) w p)
      (cls (expLaw (U θ)) fun q I => C θ I (ambient q))‖ ^ 2

/-- b.cost-smooth: the trace of the conditional cost of a finite region `Q` is `e^{-K}` for a smooth
function `K` of the spins at the outer neighbours of `Q`, for every finite set `X` which contains
them. The exterior field is linear in these spins, so `K` is defined for all ambient vectors. -/
def CostSmooth.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → ∀ (β pen : ℝ), 0 < β → 0 < pen → ∀ (Q X : Finset (Site t w)),
    Q.Nonempty → exteriorNeighbours Q ⊆ (X : Set (Site t w)) →
    ∃ K : (X → Amb n) → ℝ, ContDiff ℝ ∞ K ∧
      (∀ u v : X → Amb n, (∀ x : X, (x : Site t w) ∈ exteriorNeighbours Q → u x = v x) →
        K u = K v) ∧
      (∀ η : Config (Site t w) n,
        Real.exp (-K fun x => (η x : Amb n)) = traceCost (condLaw β Q η) pen) ∧
      ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (u : X → Amb n), K (fun x => g (u x)) = K u

end SigmaModel.Bg

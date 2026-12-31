module

public import SigmaModel.Defs.Euclid.Parameters

/-!
# The response to an interpolation parameter
b.clk-stationary-coupling, P2:L2625–2641, L2679–2694. The free energy of a family with one
nonspatial label, the interpolation, and spatial labels otherwise.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- P2:L2690–2694. One derivative in the interpolation and one to m spatial derivatives of the
free energy. The derivatives of the potential have moments bounded by X, and by Y with the decay
in the distance q to the changed set if they contain the interpolation. Exactly one vertex of each
tree contains it, so the bound is linear in Y. A tree has at most 2(m+1) vertices, so the bound is
polynomial in X; the constant precedes X, since for the modified law X is a power of the strength.
The rate is explicit, since the users choose it before the block side. Sources: `EuclidLogTree`,
`EuclidMarkedTreeSummation`, `EuclidTreeCounting`. -/
def EuclidMarkedResponse.Stmt : Prop :=
  ∀ (d m : ℕ) (γ a M η offset scale Q : ℝ), 1 ≤ m → 0 < γ → 0 < a → 0 ≤ M → 0 < η →
    0 ≤ offset → 0 < scale → 1 ≤ Q →
  ∃ C : ℝ, 0 < C ∧
  ∀ {ι κ S : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] [PseudoMetricSpace S]
    (fine : ι → S) (site : κ → S) (q : S → ℝ) (b X Y : ℝ)
    (U : Set (Option κ → ℝ)) (W : (Option κ → ℝ) → EuclidCoords ι d → ℝ),
    0 < b → 0 ≤ X → 0 ≤ Y → EuclidFamily U W γ →
    (∀ x y, dist (fine x) (fine y) ≤ offset + scale * dist x y) →
    (∀ s, 0 ≤ q s) → (∀ s s', |q s - q s'| ≤ dist s s') →
    let ρ := min η (euclidRate γ a M / scale) / (4 * ((m+1 : ℕ) : ℝ))
    (∀ s, ∑ x, Real.exp (-ρ * dist s (fine x)) ≤ Q) →
    ∀ θ ∈ U, ∀ B : ι → ι → ℝ, EuclidRange (W θ) B a M →
      let μ := euclidLaw b (W θ)
      let p : ℝ≥0 := 2 * ((m+1 : ℕ) : ℝ≥0)
      (∀ (J : List κ) (C : List (EuclidCoord ι d)), 1 ≤ J.length + C.length →
        let ls := J.map site ++ C.map fun c => fine c.1
        (J.length + C.length ≤ m+1 →
          let f := euclidJet W (J.map some) C θ
          MemLp f (p : ℝ≥0∞) μ ∧ ∀ s₁ ∈ ls, ∀ s₂ ∈ ls,
            euclidLp μ p f ≤ X * Real.exp (-η * dist s₁ s₂)) ∧
        (J.length + C.length ≤ m →
          let f := euclidJet W (none :: J.map some) C θ
          MemLp f (p : ℝ≥0∞) μ ∧ ∀ s₁ ∈ ls, ∀ s₂ ∈ ls, ∀ s₃ ∈ ls,
            euclidLp μ p f ≤ Y * Real.exp (-η * (dist s₁ s₂ + q s₃)))) →
      ∀ (label : Fin m → κ) (i : Fin m),
        |euclidParamPartial (fun u => euclidFreeEnergy b (W u))
            (none :: List.ofFn fun k => some (label k)) θ| ≤
          C * (1+X)^(2*m+1) * Y * Real.exp (-ρ * q (site (label i)))

end
end SigmaModel

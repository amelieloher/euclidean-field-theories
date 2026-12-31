module

public import SigmaModel.Defs.Grad.Weights
public import Mathlib.Analysis.Matrix.PosDef

/-!
# p.grad.velocity/equiv, u.grad.metricDual, u.grad.pairCancellation
P2:L3301–3319, L3384–3409, L3447–3455, L3499.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Grad
open MeasureTheory
open scoped ContDiff

namespace SigmaModel

/-- The pair weights may have negative entries. The mass and weighted absolute
row bound control the metric on every legal chart, including the final level. -/
def GradMetricEquivalence.Stmt : Prop :=
  ∀ a B : ℝ, 0 < a → 0 < B →
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
    ∀ Kvel τ : ℝ, 0 ≤ Kvel → 0 < τ → τ ≤ τ₀ →
    ∀ (R n : ℕ) [NeZero R], 3 ≤ R →
    ∀ W : Matrix (Site R R) (Site R R) ℝ,
      (∀ x, ∑ y, Real.exp (a * siteDist x y) * |W x y| ≤ B) →
      (∀ x, 3/4 ≤ rowMass W x ∧ rowMass W x ≤ 5/4) →
      ∀ q ∈ chart τ, ∀ v : Site R R → Amb n,
        Tangent q v →
        (3/4-C*τ^2)*countSq v ≤ metric Kvel W q v ∧
        metric Kvel W q v ≤
          (5/4+C*τ^2+16*Kvel+(2*τ)^Compact.p)*countSq v ∧
        countSq v / 2 ≤ metric Kvel W q v

/-- The squared dual is continuous in a tangent covector and base point on the
domain of uniform positivity. At the zero covector the unit sublevel contains zero.
P2:L3499, with the measurability and boundedness needed by L3501. -/
def GradMetricDual.Stmt : Prop :=
  ∀ (R n : ℕ) [NeZero R] (τ Kvel κ : ℝ), 0 < κ →
    ∀ W : Matrix (Site R R) (Site R R) ℝ,
    (∀ (q : Config (Site R R) n) (_ : q ∈ chart τ), ∀ v, Tangent q v →
      κ * countSq v ≤ metric Kvel W q v) →
    (∀ (q : Config (Site R R) n) (_ : q ∈ chart τ)
        (ξ : (Site R R → Amb n) →L[ℝ] ℝ),
      let M := metric Kvel W q
      let P := dualSq q M ξ.toLinearMap
      BddAbove (dualSet q M ξ.toLinearMap) ∧ 0 ≤ P ∧
      P = sSup {a | ∃ v, Tangent q v ∧ v ≠ 0 ∧ a = (ξ v)^2 / M v} ∧
      (∀ v, Tangent q v → (ξ v)^2 ≤ P * M v) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ v, Tangent q v → (ξ v)^2 ≤ C * M v) → P ≤ C)) ∧
    ContinuousOn (fun p : Config (Site R R) n × ((Site R R → Amb n) →L[ℝ] ℝ) =>
      dualSq p.1 (metric Kvel W p.1) p.2.toLinearMap)
      ((chart τ).prod Set.univ)

/-- P2:L3396, signed polarization with row sum one. General symmetric bilinear
forms include both Euclidean squared norm and the area form. -/
def GradPairPolarization.Stmt : Prop :=
  ∀ (Y E : Type) [Fintype Y] [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
    (∀ u v, B u v = B v u) →
    ∀ p p' : Y → ℝ, (∑ Y, p Y) = 1 → (∑ Y, p' Y) = 1 →
    ∀ V : Y → E,
      let F := fun s => B s s
      let a := ∑ Y, p Y • V Y
      let a' := ∑ Y, p' Y • V Y
      let bracket := fun r : Y → ℝ =>
        (∑ Y, ∑ Z, r Y * r Z * F (V Y - V Z)) / 2
      (∑ Y, ∑ Z, p Y * p' Z * F (V Y - V Z)) =
        F (a-a') + bracket p + bracket p'

end SigmaModel

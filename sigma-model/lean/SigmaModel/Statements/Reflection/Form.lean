module

public import SigmaModel.Defs.Reflection.Limits
public import SigmaModel.Statements.Bg.Oper.Edge
public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity

/-!
# u.s1415.planeform (L285–L291, L6599–L6604)

Reuse `reflForm`, `reflect`, `shiftOne` and `IsHalfLocal`.
Bounded measurable tests, composed with continuous site permutations, give integrable products.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- L6599: both cuts are positive on a dyadic local limit. Use `Bg.ReflectionPlaneForm` for the
sequence of dyadic sides, which are even since they are at least three. -/
def PlaneCutPositivity.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (β : ℝ), 0 ≤ β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)), IsDyadicPlaneLimit hn β μ →
    ∀ (F : Config (Site 0 0) n → ℝ), IsHalfLocal F →
      0 ≤ reflForm μ.1 F F ∧ 0 ≤ reflForm μ.1 F (F ∘ shiftOne)

/-- L6599–L6604: reflection symmetry and translation invariance give the two adjoint
identities. The `L²` bound and `Bg.EdgeIteration` give contractivity on the form,
including for vectors of zero reflected norm. -/
def PlaneReflectionTransfer.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (β : ℝ), 0 ≤ β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)), IsDyadicPlaneLimit hn β μ →
    ∀ (F G : Config (Site 0 0) n → ℝ), IsHalfLocal F → IsHalfLocal G →
      reflForm μ.1 F G = reflForm μ.1 G F ∧
      reflForm μ.1 F (G ∘ shiftOne) = reflForm μ.1 (F ∘ shiftOne) G ∧
      reflForm μ.1 (F ∘ shiftOne) (F ∘ shiftOne) ≤ reflForm μ.1 F F ∧
      |reflForm μ.1 F G| ≤
        (∫ q, F q ^ 2 ∂μ.1).sqrt * (∫ q, G q ^ 2 ∂μ.1).sqrt

end SigmaModel

module

public import SigmaModel.Statements.Prob.Sphere

/-!
# Small random rotations with their paths, P2:L6213–6215
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- A random rotation of the sphere with uniform orbits, joined to the identity by a path of
rotations; on a set of positive probability the path is slow. P2:L6213–6223. -/
def GapSmallRotation.Stmt : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
  ∃ (O : Type) (_ : MeasurableSpace O) (η : Measure O) (_ : IsProbabilityMeasure η)
    (act : ℝ × (O × Sph n) → Sph n) (B : Set O),
    Measurable act ∧ MeasurableSet B ∧ η B ≠ 0 ∧
    (∀ o q, act (0,(o,q)) = q) ∧
    (∀ q, η.map (fun o => act (1,(o,q))) = sphUnif n) ∧
    ∀ o ∈ B, (∀ t ∈ Set.Icc (0:ℝ) 1, (sphUnif n).map (fun q => act (t,(o,q))) = sphUnif n) ∧
      ∀ q, LipschitzOnWith ε.toNNReal (fun t => act (t,(o,q))) (Set.Icc 0 1)

end SigmaModel

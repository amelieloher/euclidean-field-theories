module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# b.cpt.weighted-implicit, P2:L1046–1053

Coordinate arrays indexed by flattened tangent frames and parameter labels.
Different coordinates at one site can have distance zero.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- Unit direction in either the unknown or the parameter array. -/
def implicitDirection {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (i : X ⊕ Y) : (X → ℝ) × (Y → ℝ) :=
  match i with
  | .inl x => (Pi.single x 1, 0)
  | .inr y => (0, Pi.single y 1)

/-- Mixed partial of a vector force in one output coordinate. -/
def implicitPartial {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ) (u : (X → ℝ) × (Y → ℝ))
    (x : X) (k : ℕ) (a : Fin k → X ⊕ Y) : ℝ :=
  (iteratedFDeriv ℝ k F u (implicitDirection ∘ a)) x

/-- The derivative of the force with respect to the unknowns. -/
def implicitHessian {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ) (u : (X → ℝ) × (Y → ℝ)) : Matrix X X ℝ :=
  Matrix.of fun x y => implicitPartial F u x 1 (fun _ => Sum.inl y)

end
end SigmaModel

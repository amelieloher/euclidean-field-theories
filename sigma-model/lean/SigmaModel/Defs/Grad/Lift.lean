module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Defs.Stiff.Input

/-!
# x.grad.lift, u.grad.localTaylor
P2:L3073–3086, L3110–3128. Frames travel only to first order along a
supplied tangent velocity. The Euclidean inverse is a weak relation.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Grad

open Compact Stiff

noncomputable section

variable {g : Grid} {d : ℕ}

def localScale (D : ConditionalData g d) (α : ℝ)
    (V : Config g.Y (d+1)) (x : g.X) : ℝ :=
  D.b ^ (-(1/2 : ℝ)) + edgeAverage α (Bg.ambientConfig V) (g.index x)

def generator (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) :=
  fun Y => Bg.spinGenerator (V Y : Amb (d+1)) (w Y)

def meanGenerator (D : ConditionalData g d) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) →L[ℝ] Amb (d+1) :=
  ∑ Y, g.P D.φ D.incoming.K x Y • generator V w Y

def dotT (D : ConditionalData g d) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) :=
  ‖g.predict D.φ D.incoming.K V x‖⁻¹ •
    Bg.spinProj (D.pred V x) (∑ Y, g.P D.φ D.incoming.K x Y • w Y)

def frameVelocity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) →L[ℝ] Amb (d+1) :=
  meanGenerator D V w x + Bg.spinGenerator (D.pred V x)
    (dotT D V w x - meanGenerator D V w x (D.pred V x))

/-- The existing Stiff variation, with the frame differential prescribed by L3082.
The basis expansion is literal and equals E on an isometric frame. -/
def gradVariation (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (w : g.Y → Amb (d+1)) : Variation g d where
  w := w
  frameDot := fun x => ∑ j : Fin d,
    (innerSL ℝ (EuclideanSpace.single j 1)).smulRight
      (frameVelocity D V w x (E x (EuclideanSpace.single j 1)))

def dotPotential (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (w : g.Y → Amb (d+1)) : EuclidCoords g.X d → ℝ :=
  D.variationW V E none (gradVariation D V E w)

def liftVelocity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (w : g.Y → Amb (d+1))
    (r : EuclidCoords g.X d → EuclidCoords g.X d)
    (z : EuclidCoords g.X d) : g.X → Amb (d+1) :=
  fun x => frameVelocity D V w x (D.q V E z x) +
    fderiv ℝ (fun z' => D.q V E z' x) z (r z)

def IsResponse (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (w : g.Y → Amb (d+1))
    (r : EuclidCoords g.X d → EuclidCoords g.X d) : Prop :=
  ∃ dr, EuclidSolves (j := 1) D.b (D.W V E)
    (fun z A => -euclidGrad (dotPotential D V E w) z (A 0))
    (fun z A => r z (A 0)) dr

/-- Compact residual spin measure, with the original conditional normalizer. -/
def compactResidual (D : ConditionalData g d) (V : Config g.Y (d+1)) :=
  g.conditionalFine D.φ D.tests D.b D.incoming.U D.centres D.Z V

abbrev SpinVelocity (g : Grid) (d : ℕ) :=
  Config g.X (d+1) × (g.X → Amb (d+1))

end
end SigmaModel.Grad


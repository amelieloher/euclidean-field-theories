module

public import SigmaModel.Statements.Bg.Sphere.Basic

/-!
# b.sphere-calculus

b.form-complex and u.model.closable use the projected gradient and extension independence
(L213–238, L7400–7403). p.mob.direction/ii and t.cost/iii use the chain rule and
equivariant velocity (L5313–5348, L5382–5405). u.s1213.mixed uses projected coordinate
directions at distinct sites (L4829, L5456–5467). For the weighted adjoint used by
p.cost.forms/iii, l.mob.score, l.mob.trials/iv, x.s1415.score, l.scr.pair/ii,
e.scr.bracket and l.scr.grid (L4749, L5416–5474, L5553–5559, L5731–5734,
L5909–5970, L6024–6032, L6086–6120), see `RotationIBP.Stmt`.
Coordinate signs for u.s1213.positive (L5527) are in `SphereUniform.Stmt`.
-/

@[expose] public section

open scoped ContDiff

namespace SigmaModel.Bg

/-- The normalized coordinate-plane generators form a Parseval frame for the tangent.
The reconstruction holds on every vector, giving the projection also off the tangent.
The second identity compares the rotation energy with that of projected coordinate
directions for real or complex tests and Hilbert-valued observations. -/
def SphereCalculus.Stmt : Prop :=
  ∀ (n : ℕ) (q : Sph n),
    (∀ v : Amb n, (∑ a : RotPlane n, inner ℝ (planeGenerator a q) v •
      planeGenerator a q) = spinProj q v) ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : Amb n →L[ℝ] E),
      (∑ a : RotPlane n, ‖D (planeGenerator a q)‖ ^ 2) =
        ∑ i : Fin n, ‖D (spinProj q (EuclideanSpace.single i 1))‖ ^ 2

/-- Horizontal lift (L594–L596), including zero velocity. The squared norm in the last
formula is the half Hilbert–Schmidt norm squared of the skew matrix. -/
def HorizontalGenerator.Stmt : Prop :=
  ∀ (n : ℕ) (q : Sph n) (v : Amb n), inner ℝ (q : Amb n) v = 0 →
    let A := spinGenerator q v
    SpinSkew A ∧ A q = v ∧ ‖A‖ = ‖v‖ ∧
    (∑ i : Fin n, ‖A (EuclideanSpace.single i 1)‖ ^ 2) = 2 * ‖v‖ ^ 2 ∧
    ∀ B : Amb n →L[ℝ] Amb n, SpinSkew B → B q = v →
      (∑ i : Fin n, ‖B (EuclideanSpace.single i 1)‖ ^ 2) =
        2 * ‖v‖ ^ 2 + ∑ i : Fin n, ‖(B - A) (EuclideanSpace.single i 1)‖ ^ 2

/-- Two ambient extensions agreeing on spins have the same derivative on tangent
velocities. The caller supplies tangency by projection or by skewness. -/
def TangentDerivativeCongr.Stmt : Prop :=
  ∀ {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (F G : (ι → Amb n) → E), ContDiff ℝ 1 F → ContDiff ℝ 1 G →
    (∀ q : Config ι n, F (ambientConfig q) = G (ambientConfig q)) →
    ∀ (q : Config ι n) (v : ι → Amb n),
      (∀ x, inner ℝ (q x : Amb n) (v x) = 0) →
      fderiv ℝ F (ambientConfig q) v = fderiv ℝ G (ambientConfig q) v

end SigmaModel.Bg

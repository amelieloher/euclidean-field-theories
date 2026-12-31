module

public import SigmaModel.Statements.Stable.PDE
public import SigmaModel.Statements.Stable.Lines

/-!
# Exclusion of a double root

Node u.s1415.cone, L6462–L6491. The cone and wave statements are polynomial identities
or inequalities. They involve no measurability or integrability hypotheses.
-/

@[expose] public section

open MvPolynomial Set

namespace SigmaModel

/-- u.s1415.cone, L6462–L6474 and L6486. From the PDE, take the lowest term and
differentiate it along the axis to obtain the annihilated normalized quadratic.
Inputs are `RotorPDE.Stmt`, `RotorStableAxis.Stmt`, `Bg.HurwitzTube.Stmt` and
Gauss–Lucas for the derivatives of the real-rooted lines. -/
def RotorCollisionQuadratic.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ)
    (F : RotorPoly V d) (a : V × Fin (d + 1) → ℝ) (m : ℕ),
    F.Stable → eval 0 F = 0 → eval 0 (rotorAxisDeriv d F) = 0 →
    g.collisionOp d N δ t F = (1 / 2 : ℝ) • (rotorEuler a F - (m : ℝ) • F) →
    ∃ G : RotorPoly V d, RotorConeQuadratic G ∧ g.collisionOp d N δ t G = 0

/-- u.s1415.cone, L6474–L6477. Polarization has nonnegative pairing on the closed cone.
Port `S1415.form_nonneg_on_cone` for the symmetric bilinear form of the quadratic. -/
def RotorConePairing.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) (G : RotorPoly V d), RotorConeQuadratic G →
    ∀ x ∈ rotorCone V d, ∀ y ∈ rotorCone V d, 0 ≤ rotorPolar G x y

/-- u.s1415.cone, L6479–L6485. Use `RotorConePairing.Stmt` on the two boundary
directions. The wave operator is a constant here, and the inequality includes the empty S. -/
def RotorWaveNonnegative.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) (G : RotorPoly V d), RotorConeQuadratic G →
    ∀ S : Finset V, 0 ≤ eval 0 (rotorWave d S G)

/-- u.s1415.cone, L6486–L6491. Expand the wave operator for an edge with distinct
endpoints. With the signs supplied by `RotorWaveNonnegative.Stmt`, the value of the
collision operator at zero is bounded below by the positive longitudinal term. -/
def RotorCollisionLowerBound.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V),
    g.Ferromagnetic → ∀ (N : V → ℕ) (δ t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    (∀ i, g.incidentWeight i / 2 ≤ (N i : ℝ)) →
    ∀ G : RotorPoly V d, G.IsHomogeneous 2 → eval (rotorAxis V d) G = 1 →
    (∀ i, 0 ≤ eval 0 (rotorWave d {i} G)) →
    (∀ e ∈ g.edges, 0 ≤ eval 0 (rotorWave d {e.1, e.2} G)) →
    2 * δ ≤ eval 0 (g.collisionOp d N δ t G)

end SigmaModel

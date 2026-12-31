module

public import SigmaModel.Defs.Geom.Mobius
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# b.del.mobius, P2:L4094–4127

The conformal dilation and chord formula are separated from the harmonic
kernel calculations and the normalized sphere integral. The new C3 proof uses
the upper half-space formulas and the maximum principle, not a limiting image density.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace SigmaModel

/-- Half-space version of P2:L4096–4104.
The lower bound on the denominator for unit w follows from η>0. -/
def HalfSpaceMobiusGeometry.Stmt : Prop :=
  ∀ (y : E2) (η : ℝ), 0 < η →
    ContDiffOn ℝ ∞ (halfSpaceMobius y η) {w | halfSpaceMobiusDenom y η w ≠ 0} ∧
    ∀ w : Sph 3,
      0 < halfSpaceMobiusDenom y η w ∧ ‖halfSpaceMobius y η w‖ = 1 ∧
      halfSpaceMobius (-η⁻¹ • y) η⁻¹ (halfSpaceMobius y η w) = (w : Amb 3) ∧
      (∀ v : Amb 3, inner ℝ (w : Amb 3) v = 0 →
        ‖fderiv ℝ (halfSpaceMobius y η) w v‖ ^ 2 =
          halfSpaceMobiusDilation y η w * ‖v‖ ^ 2)

/-- The half-space Poisson equation in C3 of the new joining proof.
The differential operator is Δ_y + ∂_η² − η⁻¹∂_η. -/
def HalfSpaceMobiusKernel.Stmt : Prop :=
  ∀ w : Sph 3,
    let p := fun z : E2 × ℝ => halfSpaceMobiusDilation z.1 z.2 w
    ContDiffOn ℝ ∞ p {z | 0 < z.2} ∧
    ∀ z : E2 × ℝ, 0 < z.2 →
      (∑ i : Fin 2, iteratedFDeriv ℝ 2 p z
        ![(EuclideanSpace.single i 1, 0), (EuclideanSpace.single i 1, 0)]) +
        iteratedFDeriv ℝ 2 p z ![(0, 1), (0, 1)] -
        fderiv ℝ p z (0, 1) / z.2 = 0

/-- Joint smoothness in the half-space point and the spin, needed to
differentiate the energy under the integral and to move the map along a path of half-space points. -/
def HalfSpaceMobiusSmooth.Stmt : Prop :=
  let Ω : Set ((E2 × ℝ) × Amb 3) := {p | halfSpaceMobiusDenom p.1.1 p.1.2 p.2 ≠ 0}
  IsOpen Ω ∧ (∀ (y : E2) (η : ℝ) (w : Sph 3), 0 < η → ((y, η), (w : Amb 3)) ∈ Ω) ∧
  ContDiffOn ℝ ∞ (fun p : (E2 × ℝ) × Amb 3 => halfSpaceMobius p.1.1 p.1.2 p.2) Ω ∧
  ContDiffOn ℝ ∞ (fun p : (E2 × ℝ) × Amb 3 => halfSpaceMobiusDilation p.1.1 p.1.2 p.2) Ω

/-- The normalized half-space kernel used for h in C3 has mass one in the
stereographic plane. This is the two-dimensional radial integral, uniform
under translations and positive dilations. -/
def HalfSpacePoissonMass.Stmt : Prop :=
  ∀ (y : E2) (η : ℝ), 0 < η →
    let p := fun z : E2 => η ^ 2 / (η ^ 2 + ‖z - y‖ ^ 2) ^ 2
    Integrable p ∧ (∫ z, p z) = Real.pi

end SigmaModel

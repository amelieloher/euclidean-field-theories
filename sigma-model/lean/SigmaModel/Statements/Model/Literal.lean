module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import SigmaModel.Defs.Density
public import SigmaModel.Statements.Model.Basic

/-!
# Literal formulas of the main theorems

Each statement gives a formula which the main theorems read literally its meaning in the paper: the logarithms
of Theorem A (e.transfer), the load, the second derivative at alignment and the stiffnesses `B_j` of Theorem B
(d.obs.support, x.s45.smoothnorm, e.grid), the quadratic form of the cost and the direction `e'` of Theorem C
(e.cost, t.cost/ii). The resolvent behind `hodgePairing` is in Model.ResponseDual, the real part of the
correlations of Theorem F in Model.Semigroup.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

/-- e.transfer (L280–L284). The partition function is a convergent positive integral, so its logarithm in
`IsPressure` and `excess` is literal. Used by t.mass and t.mass/pressure. -/
def PartitionPositive.Stmt : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w],
    Integrable (fun q => Real.exp (-torusEnergy β q)) (productUnif (Site t w) n) ∧
      0 < partitionFn β t w n

/-- e.cost (L370–L379, L393–L399). The cost is the value of a symmetric bilinear form in the rotation. This gives
their meaning to the trace over the coordinate planes and to the operator norm. Used by t.cost/i and t.cost/ii. -/
def RotCostQuadratic.Stmt : Prop :=
  ForFiniteSpinLaws fun {_} [_] [_] {n} ν => ∀ w : ℝ, 0 ≤ w →
    ∃ K : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ), K.IsSymm ∧
      ∀ A, rotCost ν w A = K A A

/-- t.cost/ii (L396–L398, L5156). The mean spin of a nonempty set vanishes with probability zero, so
`meanDir` is a unit vector almost surely. -/
def MeanSpinNonzero.Stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (β : ℝ) (R : ℕ) [NeZero R] (S : Finset (Site R R)), S.Nonempty →
    ∀ᵐ η ∂torusLaw β R R n, (∑ x ∈ S, (η x : Amb n)) ≠ 0 ∧ ‖meanDir η S‖ = 1

/-- t.cost/ii (L373, L396–L398). A square of side ℓ at most R has ℓ² sites, and its translate by ℓ is
disjoint from it when 2ℓ ≤ R. So `e'` depends only on the spins off Q. -/
def SquareGeometry.Stmt : Prop :=
  ∀ (R ℓ : ℕ) [NeZero R] (a : Site R R), ℓ ≤ R →
    (square a ℓ).card = ℓ ^ 2 ∧
      (2 * ℓ ≤ R → Disjoint (square a ℓ) (square (a + ((ℓ : ZMod R), 0)) ℓ))

/-- e.grid (L262–L270). `B_j` exists at every level of the grid and is at least `H`. So no clause of
t.stiff or t.cost with `∀ B, IsRemaining …` at a level of the grid is empty. -/
def GridRemaining.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ), 2 ≤ L → ∀ (H β : ℝ), (2 * Real.pi)⁻¹ ≤ H → H ≤ β →
    ∀ j ≤ gridTop n L H β, ∃ B, IsRemaining n β ((L : ℝ) ^ j) B ∧ H ≤ B

/-- d.obs.support (L1047; E2). The least load exists for a positive window: the infimum in `load` is attained. -/
def LoadAttained.Stmt : Prop :=
  ∀ (l M : ℕ) (P : Finset (Site l l)), 1 ≤ M → 1 ≤ load M P ∧ HasLoad M P (load M P)

/-- x.s45.smoothnorm (L1072–L1079). The members of a regular family of smooth errors are twice differentiable
along the affine configurations at alignment, so the second derivative in the field `affine` of
`BulkData.IsRegular` is literal. The derivatives come from the field `smooth` of `SmoothFamily.IsRegular`. -/
def AffineJetSmooth.Stmt : Prop :=
  ∀ (n : ℕ) (F : SmoothFamily n 0) (M : ℕ) (u s δ : ℝ), 0 < u → F.IsRegular M u s δ →
    ∀ (o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) (e v : Amb n) (h : IsFrame e v),
      ContDiffAt ℝ 2 (fun t : ℝ => F o P X fun x => tilt h (t * (coordInt x.1 - coordInt o.1 : ℤ))) 0

end SigmaModel

module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Defs.Lift.Gaussian
public import SigmaModel.Statements.Bg.Sphere.ShortestRotation

/-!
# Parent coordinates on an auxiliary torus

x.s1011.chart and e.lift.flat, L3866–L3900. The argument is in fixed ambient coordinates.
The precision is the identity on the normal directions, which the spin readout ignores.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel

noncomputable section

/-- Data of L3866–L3877 on one auxiliary torus. -/
structure LiftChart (X Y : Type) (n : ℕ) where
  /-- Strength of the observation. -/
  strength : ℝ
  /-- Parent of each input site. -/
  parent : X → Y
  /-- The compensated kinetic kernel from `spinActionKernel`. -/
  kinetic : Matrix X X ℝ
  /-- Averaging matrix for this step. -/
  avg : Matrix Y X ℝ
  /-- The localized action from `spinActionFold`. -/
  action : Config X n → ℝ
  /-- Minus the log of the observation density from `TorusChain.locTransition`. -/
  cost : Config X n → Config Y n → ℝ

namespace LiftChart

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} (D : LiftChart X Y n)

abbrev Coord (X : Type) (n : ℕ) := X × Fin n

/-- The input tangent projection as a matrix. -/
def tangent (V : Config Y n) : Matrix (Coord X n) (Coord X n) ℝ :=
  open Classical in
  Matrix.of fun i j => if i.1 = j.1 then
    Bg.spinProj (V (D.parent i.1)) (EuclideanSpace.single j.2 1) i.2
  else 0

/-- The matrix of the quadratic part with unit precision in the normal directions. -/
def precision (V : Config Y n) : Matrix (Coord X n) (Coord X n) ℝ := by
  classical
  let P := D.tangent V
  exact P * Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg)) * P + (1 - P)

/-- The linear part of the parent-coordinate action. -/
def drift (V : Config Y n) : Coord X n → ℝ :=
  (spinNoise D.strength)⁻¹ •
    (D.tangent V *ᵥ (Matrix.of (spinCovCoords n D.kinetic) *ᵥ fun i =>
      (V (D.parent i.1) : Amb n) i.2))

/-- Clipped tangent coordinate, with plateau radius `(log b)^60`. -/
def clip (V : Config Y n) (z : Coord X n → ℝ) (x : X) : Amb n :=
  spinChartClip (Real.log D.strength ^ 3) (spinChartProject (V (D.parent x)) z x)

/-- The spin readout after radial clipping. -/
def read (V : Config Y n) (z : Coord X n → ℝ) : Config X n :=
  fun x => spinChartPoint (V (D.parent x)) (spinNoise D.strength) (Real.log D.strength ^ 3)
    (spinChartProject (V (D.parent x)) z x)

/-- Open chart in ambient coordinates. Its differential is used before clipping. -/
def openRead (V : Config Y n) (z : Coord X n → ℝ) (x : X) : Amb n :=
  Bg.spinGraphChart (V (D.parent x))
    (spinNoise D.strength • spinChartProject (V (D.parent x)) z x)

/-- The input coordinates of a spin configuration in the open parent chart. -/
def coordinates (q : Config X n) (V : Config Y n) : Coord X n → ℝ :=
  fun i => ((spinNoise D.strength)⁻¹ • Bg.spinProj (V (D.parent i.1)) (q i.1) : Amb n) i.2

/-- The clipped perturbation W, including the negative log of the area Jacobian. -/
def perturbation (V : Config Y n) (z : Coord X n → ℝ) : ℝ :=
  let y := fun i : Coord X n => D.clip V z i.1 i.2
  let area := ∑ x, Real.log (1 - spinNoise D.strength ^ 2 * ‖D.clip V z x‖ ^ 2) / 2
  D.action (D.read V z) + D.cost (D.read V z) V + area -
    spinChartQuadratic (D.precision V) (-D.drift V) y

/-- Coherence in an open common chart about e. -/
def IsCoherent (e : Sph n) (V : Config Y n) : Prop :=
  ∀ Y₀, 0 < inner ℝ (e : Amb n) (V Y₀ : Amb n) ∧
    ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (V Y₀ : Amb n)‖ ≤ Real.log D.strength ^ 45

/-- Output readout at a common pole. The coherence box guarantees the chart is open. -/
def outputAt (e : Sph n) (w : Coord Y n → ℝ) : Config Y n :=
  open Classical in
  fun j =>
    let v := Bg.spinGraphChart e (spinNoise D.strength • spinChartProject e w j)
    if h : v ∈ Metric.sphere (0 : Amb n) 1 then ⟨v, h⟩ else e

/-- Orthogonal frame change from a common pole to the parent at each input site. -/
def commonFrame (e : Sph n) (V : Config Y n) : Matrix (Coord X n) (Coord X n) ℝ :=
  open Classical in
  Matrix.of fun i j => if i.1 = j.1 then
    Bg.spinMatrix (Bg.shortestRotation e (V (D.parent i.1))) i.2 j.2
  else 0

/-- Ambient common coordinates of the spin readout, with z in the fixed pole frame. -/
def flatCoords (e : Sph n) (w : Coord Y n → ℝ) (z : Coord X n → ℝ) : Coord X n → ℝ :=
  let V := D.outputAt e w
  let q := D.read V (D.commonFrame e V *ᵥ z)
  fun i => ((spinNoise D.strength)⁻¹ • Bg.spinProj e (q i.1) : Amb n) i.2

/-- The flat precision in the common pole frame, using the full kinetic matrix. -/
def flatPrecision (e : Sph n) (K : Matrix X X ℝ) : Matrix (Coord X n) (Coord X n) ℝ := by
  classical
  let P := D.tangent (fun _ => e)
  exact P * Matrix.of (spinCovCoords n (K + D.avgᵀ * D.avg)) * P + (1 - P)

/-- The flat drift, with the parent coordinates copied to the fine grid. -/
def flatDrift (e : Sph n) (K : Matrix X X ℝ) (w : Coord Y n → ℝ) : Coord X n → ℝ :=
  let P := D.tangent (fun _ => e)
  P *ᵥ (Matrix.of (spinCovCoords n K) *ᵥ fun i => w (D.parent i.1, i.2))

end LiftChart
end
end SigmaModel

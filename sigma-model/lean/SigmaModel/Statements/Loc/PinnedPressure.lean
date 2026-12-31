module

public import SigmaModel.Statements.Loc.Determinant
public import SigmaModel.Statements.Loc.Bonds
public import SigmaModel.Statements.Loc.Prefix
public import SigmaModel.Statements.Loc.Rectangle

/-! e.loc.pin/lower, e.loc.pin/upper (L3152-L3179) and e.loc.bulk/lower,
e.loc.bulk/upper (L3181-L3200). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- The precise tangent Gaussian log integral after one pin (L3176-L3177). -/
noncomputable def locPinnedLog (n : ℕ) (b : ℝ) (κ : Lattice → ℝ)
    (t w : ℕ) [NeZero t] [NeZero w] : ℝ :=
  let a := (t : ℝ) * w
  let d := (n : ℝ) - 1
  (a - 1) * (-Real.log (locSphereArea n) + d / 2 * Real.log (2 * Real.pi / b)) -
    d / 2 * (locReducedLog κ t w - Real.log a)

/-- A scalar one-sided estimate, with the sign selected before the data. -/
def LocScalarBound (upper : Bool) (x centre error : ℝ) : Prop :=
  if upper then x ≤ centre + error else centre - error ≤ x

/-- Link the edge geometry to bulk precision via the Obs root relation (L932–L946).
The chord estimates obtain the requisite form identity from `StepGeometry.IsValid.root`
and `FreeKernelFold.Stmt` applied to the free tower. -/
def LocPressureRoots (K : StepRules) (κ : ℕ → Lattice → ℝ) (rate C : ℝ) : Prop :=
  ∀ i, EdgeCoef.IsRoot (fun x μ ν => K.geom.edge i (toPlane x) μ ν)
    (κ i) K.geom.c₀ rate C

/-- The two pins use identical data and the same chart range. At bounded bare sides the
energy estimate of L3157 replaces the chessboard tail. The pressure statements use actual
microscopic partition integrals `partitionFn`, and the regular prefix on rectangles comes
from `LocRectanglePrefix.Stmt`. `LocPinnedCovariance.Stmt` identifies the free determinant. -/
def LocPinnedBound (upper : Bool) : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (K : StepRules)
      (σ : ℕ → ℕ → ℝ) (C_L rate Croot : ℝ),
    3 ≤ C_L → (ordinaryGrid φ L).IsRegular A → K.grid = (fun _ => ordinaryGrid φ L) →
    K.geom.IsValid φ L C_L → K.geom.c₀ ≤ 1 → (∀ i, CoefBound (K.poly i) σ C_L) →
    ∀ κ : ℕ → Lattice → ℝ, κ 0 = laplaceForm → (∀ i, IsForm F (κ i)) →
    LocPressureRoots K κ rate Croot → K.sym = Finset.univ →
    ∃ E : ℕ, ∀ P Dlog : ℝ, 1000 ≤ P → ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
    ∀ bareMax : ℕ, ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i t w : ℕ) [NeZero t] [NeZero w], b 0 = β → (Y 0).vol = 0 →
    (∀ k ≤ i, s.InRange k (b k)) → LocScaleRange n L P Dlog s i (b i) →
    b₀ ≤ b i → 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
    (4 ∣ t ∧ 4 ∣ w) ∨ (i = 0 ∧ t ≤ bareMax ∧ w ≤ bareMax) →
    (max t w : ℝ) ≤ Real.sqrt (b i) * Real.log (b i) ^ (-12 : ℤ) →
    (i = 0 ∨ K.IsAvailable s β b Y i (rectChain (towerSide L t i) (towerSide L w i))) →
    LocScalarBound upper
      (Real.log (partitionFn β (towerSide L t i 0) (towerSide L w i 0) n))
      ((t : ℝ) * w * (Y i).vol + locPinnedLog n (b i) (κ i) t w)
      (C * t * w * (b i)⁻¹ * Real.log (b i) ^ E)

/-- The lower pinned integral, using a tangent Gaussian box and its coordinate tail
(`Bg.GaussianCoordinateTail.Stmt`, L3170-L3177). -/
def LocPinLower.Stmt : Prop := LocPinnedBound false

/-- The upper pinned integral. Drop the longitudinal energy and use the Gaussian Jacobian
moment (`Bg.GaussianExponentialMoment.Stmt`, L3157-L3168). -/
def LocPinUpper.Stmt : Prop := LocPinnedBound true

/-- The common formulation of the two bounds on pressure per current site. The shared prefix
assures availability on the auxiliary periods and fixes the volume scalar independently of
those periods. At level zero the volume scalar vanishes (L2767). -/
def LocBulkBound (upper : Bool) : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (K : StepRules)
      (σ : ℕ → ℕ → ℝ) (C_L rate Croot : ℝ),
    3 ≤ C_L → (ordinaryGrid φ L).IsRegular A → K.grid = (fun _ => ordinaryGrid φ L) →
    K.geom.IsValid φ L C_L → K.geom.c₀ ≤ 1 → (∀ i, CoefBound (K.poly i) σ C_L) →
    ∀ κ : ℕ → Lattice → ℝ, κ 0 = laplaceForm → (∀ i, IsForm F (κ i)) →
    LocPressureRoots K κ rate Croot → K.sym = Finset.univ →
    ∃ E : ℕ, ∀ P Dlog : ℝ, 1000 ≤ P → ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β p : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (i : ℕ),
    b 0 = β → (Y 0).vol = 0 → IsPressure n β p →
    (∀ k ≤ i, s.InRange k (b k)) → LocScaleRange n L P Dlog s i (b i) →
    b₀ ≤ b i → (i = 0 ∨ K.HasPrefix s C_L β b Y i) →
    LocScalarBound upper ((L : ℝ) ^ (2 * i) * p)
      ((Y i).vol + locGaussianBulk n (b i) (locAverageLog (κ i)))
      (C * (b i)⁻¹ * Real.log (b i) ^ E)

/-- Lower bulk bound (L3187-L3200). The paper uses periodization on tangent square tiles and
the free pin moment; the proof compares squares of sides `m` and `2m`. The Gibbs law in `IsPressure` supplies the large-square limit. -/
def LocBulkLower.Stmt : Prop := LocBulkBound false

/-- Upper bulk bound, using `LocPinUpper.Stmt`, `LocLogDet.Stmt` and nonnegative excess from
`LocRectanglePressure.Stmt` on a square of size comparable to `sqrt(b) log(b)^(-12)` (L3185). -/
def LocBulkUpper.Stmt : Prop := LocBulkBound true

/-- Bounded square determinant remainder. The exact expansion `LocLogDet.Stmt` gives it
directly. The survey also gives a proof via cell averages that precedes the shape expansion. -/
def LocLogDetSquare.Stmt : Prop :=
  ∀ F : FormClass, ∃ C : ℝ, 0 < C ∧ ∀ κ, IsForm F κ →
    ∀ (v : ℕ) [NeZero v], 3 ≤ v →
      |locReducedLog κ v v - (v : ℝ) ^ 2 * locAverageLog κ - 2 * Real.log v| ≤ C

end SigmaModel

module

public import SigmaModel.Defs.Mass.Plane
public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Statements.Reflection.Limits
public import SigmaModel.Statements.Screen.Decay

/-!
# t.mass.plane (L6584–L6594, L6596–L6634)

Use the dyadic limit and mass predicates already shared with Reflection. The slab estimates
allow arbitrary square-integrable observables of the two half-planes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

/-- L6616. Pass `ScreenDecay.Stmt` to the dyadic limit at each fixed
distance, then use the limit in `IsSpinMass`. The spin observables are bounded continuous. -/
def MassPlaneLower.Stmt : Prop :=
  ScreenDecay.Stmt →
  ∀ n : ℕ, ∀ hn : 3 ≤ n, ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
    ∀ β ≥ β₀, ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
      IsDyadicPlaneLimit (by omega : 0 < n) β μ →
      ∀ m : ℝ, IsSpinMass μ.1 m → c / rBeta n β ≤ m

/-- L6618–L6623 for local tests. From `PlaneCutPositivity.Stmt` and
`PlaneReflectionTransfer.Stmt`, powers of the positive contraction have the Rayleigh
upper bound on centred tests. Translation invariance preserves their (L^2) norms.
Boundedness on a finite probability law gives integrability. -/
def MassPlaneLocalSlab.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
  ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
  ∀ (sector : Bool) (m : ℝ),
    IsTransferMass μ.1 (fun F => sector = true → IsOInvariant F) m →
  ∀ (t : ℕ) (F G : Config (Site 0 0) n → ℝ),
    IsHalfLocal F → IsHalfLocal G → (sector = true → IsOInvariant F ∧ IsOInvariant G) →
    |covariance (F ∘ reflect) (G ∘ shiftOne^[t]) μ.1| ≤
      Real.exp (-(t * m)) * Real.sqrt (variance F μ.1 * variance G μ.1)

/-- L6623. Approximate in each half-plane with bounded local tests, averaging
over the orthogonal group in the invariant sector. Round the real width up.
Use `MassPlaneLocalSlab.Stmt`, `DyadicPlaneSpatialSymmetry.Stmt`,
`DyadicPlaneSpinSymmetry.Stmt`, `Bg.PolyDense.Stmt` and `Bg.PolyGroupAverage.Stmt`. -/
def MassPlaneSlab.Stmt : Prop :=
  MassPlaneLocalSlab.Stmt → DyadicPlaneSpatialSymmetry.Stmt → DyadicPlaneSpinSymmetry.Stmt →
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
  ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
  ∀ (sector : Bool) (m : ℝ), 0 ≤ m →
    IsTransferMass μ.1 (fun F => sector = true → IsOInvariant F) m →
    MassSlabBound μ.1 (fun F => sector = true → MassInvariantAE μ.1 F) m

/-- L6625–L6631. Choose one angle exponent and a fixed depth below the grid top.
Use `MassAngles.Stmt` at zero, where the pairing is the covariance by definition,
`DyadicFullWeakLimit.Stmt`, and spatial symmetries to place the two tests in axial
half-planes. The uncentred tests are continuous on the same finite set at every period.
The tests are local. So `PlaneAngularWitness.Stmt` follows (Mass.Assembly). -/
def MassPlaneAngleWitness.Stmt : Prop :=
  MassAngles.Stmt → MobNormalizer.Stmt →
  DyadicFullWeakLimit.Stmt → DyadicPlaneSpatialSymmetry.Stmt →
  ∀ n : ℕ, ∀ hn : 3 ≤ n, ∃ d η A β₀ : ℝ, 0 < d ∧ 0 < η ∧ η ≤ A ∧ 0 < β₀ ∧
    ∀ β ≥ β₀, ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
      IsDyadicPlaneLimit (by omega : 0 < n) β μ →
      ∃ (t : ℕ) (F G : Config (Site 0 0) n → ℝ), 1 ≤ t ∧ d * rBeta n β ≤ t ∧
        IsHalfLocal F ∧ IsHalfLocal G ∧ IsOInvariant F ∧ IsOInvariant G ∧
        η ≤ covariance (F ∘ reflect) (G ∘ shiftOne^[t]) μ.1 ∧
        Real.sqrt (variance (F ∘ reflect) μ.1 * variance (G ∘ shiftOne^[t]) μ.1) ≤ A

/-- t.mass.plane, L6584–L6594. The masses are finite and the axial spin
correlations are positive, as required by `IsSpinMass`.
Use `PlaneMasses.Stmt` for the qualitative conclusions and the two sector
bounds at the same masses. -/
def MassPlane.Stmt : Prop :=
  ∀ n : ℕ, ∀ hn : 3 ≤ n, ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β ≥ β₀, ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
      IsDyadicPlaneLimit (by omega : 0 < n) β μ →
      ∃ mAll mInv : ℝ, IsSpinMass μ.1 mAll ∧ IsTransferMass μ.1 (fun _ => True) mAll ∧
        IsTransferMass μ.1 IsOInvariant mInv ∧
        c / rBeta n β ≤ mAll ∧ mAll ≤ mInv ∧ mInv ≤ C / rBeta n β ∧
        MassSlabBound μ.1 (fun _ => True) mAll ∧
        MassSlabBound μ.1 (MassInvariantAE μ.1) mInv

end SigmaModel

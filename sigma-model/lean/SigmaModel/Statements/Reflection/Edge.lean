module

public import SigmaModel.Defs.Reflection.Edge
public import SigmaModel.Defs.Reflection.Limits
public import SigmaModel.Statements.Bg.Oper.Edge

/-!
# u.s1415.edge and x.s1415.masses (L295–L302, L6606–L6617, L6625–L6633)

The spin correlations and the half-plane moments use bounded measurable local tests.
Coordinate polynomials are bounded and continuous on their compact finite carriers.
The proof inputs are the plane form, `Bg.EdgeMoments`, `Bg.EdgeCauchySchwarz`,
`Bg.PolyDense`, the finite-graph polynomial comparison and the relative-angle tests.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace SigmaModel

/-- L6606: the scalar moments have a root limit, provisionally in `[0,1]`.
Orthogonal invariance identifies the axial correlation with a normalized coordinate moment. -/
def PlaneSpinMoments.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    axialCorr μ.1 0 = 1 ∧ Antitone (axialCorr μ.1) ∧
    (∀ t, 0 ≤ axialCorr μ.1 t) ∧ ∃ ρ ∈ Set.Icc (0 : ℝ) 1, IsAxialRate μ.1 ρ

/-- L6606–L6609: the axial correlation dominates every transverse translate.
Use `Bg.EdgeCauchySchwarz` on the positive moment form. -/
def PlaneTransverseCorrelation.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∀ (t : ℕ), 1 ≤ t → ∀ s : ℤ,
      |∫ q, inner ℝ (q (0, 0) : Amb n) (q ((t : ZMod 0), (s : ZMod 0))) ∂μ.1| ≤
        axialCorr μ.1 t

/-- L6612–L6615: use `PlanePolynomialComparison` (p.mass.comparison) on the two disjoint supports.
The constant depends on the polynomial and support, with one bound for every distance. -/
def PlanePolynomialMoments.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∀ (F : Config (Site 0 0) n → ℝ), IsHalfPolynomial F →
      (∫ q, F q ∂μ.1) = 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ), 1 ≤ t →
        0 ≤ reflForm μ.1 F (F ∘ shiftOne^[t]) ∧
        reflForm μ.1 F (F ∘ shiftOne^[t]) ≤ C * axialCorr μ.1 t

/-- L6616: take roots at a fixed polynomial using its log-convex positive-transfer moments.
The inequality is stated for radius zero as well, before the corrected statement is resolved. -/
def PlanePolynomialRayleigh.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, IsAxialRate μ.1 ρ →
    ∀ (F : Config (Site 0 0) n → ℝ), IsHalfPolynomial F →
      (∫ q, F q ∂μ.1) = 0 →
      reflForm μ.1 F (F ∘ shiftOne) ≤ ρ * reflForm μ.1 F F

/-- L6616 and L6618–L6623 at unit separation. Pass the polynomial Rayleigh bound
through `Bg.PolyDense` on the half-plane marginal, then use positive-form Cauchy–Schwarz.
The diagonal gives the upper edge; the mixed bound also detects a zero radius. -/
def PlaneRayleighExtension.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, IsAxialRate μ.1 ρ →
    ∀ (F G : Config (Site 0 0) n → ℝ), IsHalfLocal F → IsHalfLocal G →
      (∫ q, F q ∂μ.1) = 0 → (∫ q, G q ∂μ.1) = 0 →
      |reflForm μ.1 F (G ∘ shiftOne)| ≤
        ρ * (Real.sqrt (reflForm μ.1 F F) * Real.sqrt (reflForm μ.1 G G))

/-- L6616: testing with a single spin coordinate gives the reverse edge inequality.
A common Rayleigh upper bound bounds every power on centered vectors, including the spin. -/
def PlaneSpinRayleighLower.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, IsAxialRate μ.1 ρ →
    ∀ b ∈ upperBounds (transferRatios μ.1 (fun _ => True)), ρ ≤ b

/-- L6625–L6631, used for the invariant mass. They provide centered angular tests with positive covariance,
using the zero-parameter pairing in t.mass.angles. By square and translation symmetry
put the first test on the left and the second at least one row to its right, then
reflect the first and shift the second back one row. The same continuous finite-site
tests can be used along the dyadic subsequence and centered in its limit. -/
def PlaneAngularWitness.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∃ (F G : Config (Site 0 0) n → ℝ), IsHalfLocal F ∧ IsHalfLocal G ∧
      IsOInvariant F ∧ IsOInvariant G ∧
      (∫ q, F q ∂μ.1) = 0 ∧ (∫ q, G q ∂μ.1) = 0 ∧
      0 < reflForm μ.1 F (G ∘ shiftOne)

/-- u.s1415.edge (L6606). Neighbouring spins are positively correlated at every positive `β`,
uniformly in the period. On an even torus let `Ψ(β) = ∫∫ exp(β u·v)`, which is greater than one. Jensen for the
law of disjoint dimers gives `log ∫ exp(β Σ q·q') ≥ (R²/2) log Ψ(β)`; Jensen for the Gibbs law gives
`β Σ E[q·q'] ≥ log ∫ exp(β Σ q·q')`; all `2R²` bonds have the same mean. So the mean is at least
`log Ψ(β) / (4β)`, and the bound passes to the limit. -/
def PlaneNeighbourCorrelation.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)), IsDyadicPlaneLimit hn β μ →
      0 < axialCorr μ.1 1

/-- u.s1415.edge (L6606–L6616) at every positive `β`: `m_sp` exists as a real number and equals `m_all`.
The nonvanishing step uses `PlaneNeighbourCorrelation`, not the relative angle.
Both conclusions use exactly the fixed mass predicates in `SigmaModel.Defs.Plane`. -/
def PlaneEdgeAll.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 < β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∃ m : ℝ, IsSpinMass μ.1 m ∧ IsTransferMass μ.1 (fun _ => True) m

/-- x.s1415.masses (L295–L302, L6587, L6633) without the two quantitative bounds of t.mass.plane: all three
masses exist, `m_all = m_sp` and `m_sp ≤ m_inv`. With `PlaneLimitAlongDyadic` these are the clauses of Theorem A
on the masses. The invariant mass is a real number by `PlaneAngularWitness`. -/
def PlaneMasses.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∃ m mInv : ℝ, IsSpinMass μ.1 m ∧ IsTransferMass μ.1 (fun _ => True) m ∧
      IsTransferMass μ.1 IsOInvariant mInv ∧ m ≤ mInv

end SigmaModel

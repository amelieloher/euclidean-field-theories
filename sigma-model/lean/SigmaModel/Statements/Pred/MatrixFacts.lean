module

public import SigmaModel.Defs.Pred.Matrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# u.clk.schur-perturb, b.clk-weighted-inverse, u.grad.weightsRef/Strip,
# b.tilt.polar, u.tilt.blockvar
P2:L1035–1049, L2897–2925, L3006, L3228–3240, L3288, L5455–5463.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix ENNReal

namespace SigmaModel

/-- Finite normal equations and positivity from a coercive precision.
Pure algebra, no dependence on the side or the dimension. -/
def CutNormalEquations.Stmt : Prop :=
  ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
    (∀ Y, ∑ x, g.Q φ Y x = 1) →
    K.transpose = K → (∀ x, ∑ y, K x y = 0) →
    (∀ f, 0 ≤ quadratic K f) → (g.A φ K).PosDef →
    let Q := g.Q φ
    let C := g.C φ K
    let P := g.P φ K
    let S := GridSchur g φ K
    C.PosDef ∧ S.PosSemidef ∧
    C * g.A φ K = 1 ∧ g.A φ K * C = 1 ∧
    g.A φ K * P = Q.transpose ∧ K * P = Q.transpose * S ∧
    S * Q = Q * C * K ∧ (∀ x, ∑ Y, P x Y = 1) ∧ (∀ Y, ∑ Z, S Y Z = 0)

/-- Exact differences used for the fixed-Q interpolation and the changed-length
comparison. Both inverses are read only at invertible precisions.
P2:L2897, L2922–2925, L3240, L3288. -/
def CutResolventIdentity.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (K K' : Matrix X X ℝ) (Q Q' : Matrix Y X ℝ),
    let A := K + Q.transpose * Q
    let A' := K' + Q'.transpose * Q'
    IsUnit A → IsUnit A' →
    let C := A⁻¹
    let C' := A'⁻¹
    let P := C * Q.transpose
    let P' := C' * Q'.transpose
    C - C' = C * (A' - A) * C' ∧
    A * (P - P') = (Q - Q').transpose * (1 - Q' * P') -
      Q.transpose * (Q - Q') * P' + (K' - K) * P'

/-- Plane version of the resolvent identity, with absolute convergence from
exponential entry bounds. No constants are introduced. P2:L3288. -/
def CutPlaneResolventIdentity.Stmt : Prop :=
  ∀ a B : ℝ, 0 < a → 0 < B →
    ∀ A A' C C' : Lattice → Lattice → ℝ,
      (∀ K ∈ ({A, A', C, C'} : Set (Lattice → Lattice → ℝ)), ∀ x y,
        |K x y| ≤ B * Real.exp (-a * stepNorm (x-y))) →
      IsPlaneInverse A C → IsPlaneInverse A' C' →
      C - C' = kerMul (kerMul C (A' - A)) C'

/-- Drop the positive block term in the covariance variational formula.
On a zero-mean source the solution of K u=f can be supplied as a witness;
adding a constant to u leaves the pairing unchanged. P2:L5455–5459. -/
def CutCovarianceComparison.Stmt : Prop :=
  ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
    K.PosSemidef → (g.A φ K).PosDef →
    ∀ f u : g.X → ℝ, K *ᵥ u = f →
      quadratic (g.C φ K) f ≤ ∑ x, f x * u x

/-- Polar sum with the infrared cutoff 1/L, P2:L5461–5463.
Numerical constant, uniform in L and the legal period. The smaller disk
term is bounded using its point count. Port Paper 1 L919–924. -/
def CutPolarTail.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℕ) [NeZero R], 2 ≤ L → 4 * L ≤ R →
    let p := fun x : Site R R => Bg.torusMomentum x
    let q := fun x => ∑ j, (p x j)^2
    |(∑ x ∈ Finset.univ.filter (fun x : Site R R => 1 / (L : ℝ)^2 ≤ q x),
        (q x)⁻¹) / (R : ℝ)^2 - Real.log L / (2 * Real.pi)| ≤ C ∧
    ((Finset.univ.filter (fun x : Site R R => q x < 1 / (L : ℝ)^2)).card : ℝ) *
      (L : ℝ)^2 / (R : ℝ)^2 ≤ C

/-- Covariance on equal-block reference grids (P2:L5455–5463).
The numerical logarithmic coefficient and additive constant are uniform in L.
The reference-error constant C' may depend on L and the reference error C_L. -/
def CutReferenceVariance.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ (F : FormClass) (h : ℝ), 0 < h → h < F.rate / 4 →
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ C_L : ℝ, 0 < C_L →
      ∃ C' b₀ : ℝ, 0 < C' ∧ 1 ≤ b₀ ∧
      ∀ b κ κ₀, b₀ ≤ b → ReferenceBound F h C_L b κ κ₀ →
      ∀ g : Grid, g.Legal → g.L = L → g.remainder = 0 → 4 ≤ g.coarse →
      let K := planeFold g.fine (convKer κ)
      let V := g.C φ K
      (g.A φ K).PosDef ∧
      (∀ x μ, let y := x + step g.fine g.fine μ
        V x x + V y y - 2 * V x y ≤ C) ∧
      ∀ Y, (∑ x, g.Q φ Y x * V x x) -
        (g.Q φ * V * (g.Q φ).transpose) Y Y ≤
          Real.log L / (2 * Real.pi) + C + C' / b

/-- Fold the coercivity and second moment to the finite precision, with the
same constants. P2:L2406–2408 and L2536. Finite frame restrictions can then use
Bg.SymmetricCombesThomas on the site-and-component pseudometric. -/
def CutFinitePrecision.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ g : Grid, g.Legal →
    ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∀ K : Lattice → Lattice → ℝ, PlanePeriodic g K →
      PlanePrecision g.L c B rate (g.liftA φ K) →
      let A := g.A φ (planeFold g.fine K)
      A.PosDef ∧
      (∀ f, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic A f) ∧
      (∀ x, ∑ y, |A x y| ≤ B) ∧
      ∀ x, ∑ y, |A x y| * (siteDist x y : ℝ)^2 *
        Real.exp (rate * siteDist x y / g.L) ≤ B

/-- Entrywise derivative at every parameter with an invertible symmetric
precision, including both endpoints of a positive segment. P2:L2897.
No bounds depend on the segment parameter. -/
def CutSchurDerivative.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (K D : Matrix X X ℝ) (Q : Matrix Y X ℝ) (t : ℝ),
    K.transpose = K → D.transpose = D →
    let A := fun s : ℝ => K + s • D + Q.transpose * Q
    IsUnit (A t) →
    let P := (A t)⁻¹ * Q.transpose
    ∀ y z, HasDerivAt (fun s => (1 - Q * (A s)⁻¹ * Q.transpose : Matrix Y Y ℝ) y z)
      ((P.transpose * D * P : Matrix Y Y ℝ) y z) t

/-- Periodic images of the diagonal and of the entrywise product trace.
The decay rate is independent of L; the prefactor may depend on L and B.
P2:L3276–3281. Both quantities use counting measure. -/
def CutPeriodizationErrors.Stmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧
    ∀ (L : ℕ), 2 ≤ L → ∀ B : ℝ, 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∀ g : Grid, g.Legal → g.L = L →
      ∀ W G : Lattice → Lattice → ℝ,
        PlanePeriodic g W → PlanePeriodic g G →
        (∀ x y, |W x y| ≤ B * Real.exp (-a * stepNorm (x-y))) →
        (∀ x y, |G x y| ≤ B * Real.exp (-a * stepNorm (x-y) / L)) →
        ∀ x : Lattice,
          let T := Periods.square g.fine g.fine
          let y := T.proj x
          let Wf := planeFold g.fine W
          let Gf := planeFold g.fine G
          |Gf y y - G x x| ≤ C * Real.exp (-r * g.fine / L) ∧
          Summable (fun z => W x z * G x z) ∧
          |(∑ z, Wf y z * Gf y z) - ∑' z, W x z * G x z| ≤
            C * Real.exp (-r * g.fine / L)

/-- Each column of homogeneous P sums to L² on the plane and quotient.
P2:L3238. The input is actual translation covariance, which follows from
uniqueness of the inverse on an equal grid. Constants are exact. -/
def CutReferenceColumnSum.Stmt : Prop :=
  ∀ g : Grid, g.Legal → g.remainder = 0 →
    ∀ φ G, ∀ a B : ℝ, 0 < a → 0 < B →
      (∀ x Y (z : Lattice), g.liftP φ G (x + g.L • z) (Y + z) =
        g.liftP φ G x Y) →
      PlanePredictionBound g φ G a B → (∀ x, HasSum (g.liftP φ G x) 1) →
      (∀ Y, HasSum (fun x => g.liftP φ G x Y) ((g.L : ℝ)^2)) ∧
      ∀ Y : g.Y, ∑ x : g.X,
        foldKernel (Periods.square g.fine g.fine).lift
          (Periods.square g.coarse g.coarse).proj (g.liftP φ G) x Y = (g.L : ℝ)^2

/-- An equal grid of Section 4 is the ordinary grid of Paper 1: index, average, precision,
prediction, Schur kernel and the matrix of the finite average agree. Exact identities; they
carry `DriftSchurBounds`, `DriftMapFolding` and the free tower to the reference grids.
P2:L2998–3004, L3240–3247, L3477–3481. -/
def CutEqualGrid.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ g : Grid, g.Legal → 10 ≤ g.L → g.remainder = 0 →
    let s := ordinaryGrid φ g.L
    (∀ x, g.liftIndex x = s.index x) ∧
    (∀ Y x, g.liftQ φ Y x = s.avg Y x) ∧
    (∀ κ x y, g.liftA φ (convKer κ) x y = s.precision κ x y) ∧
    g.Q φ = driftAverageMatrix s (Periods.square g.fine g.fine)
      (Periods.square g.coarse g.coarse) ∧
    ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
      Summable (fun x => |κ x|) → s.IsCovariance κ C →
      g.IsLiftInverse φ (convKer κ) C ∧
      (∀ x y z, C (x + g.L • z) (y + g.L • z) = C x y) ∧
      (∀ x Y, g.liftP φ C x Y = s.pred C x Y) ∧
      ∀ Y Z, LiftSchur g φ C Y Z = convKer (s.nextForm C) Y Z

/-- All other lifts of a displacement at most half a period cost `exp(-rate R/2)`.
The constant depends on the rate only. P2:L2891. -/
def CutPeriodImages.Stmt : Prop :=
  ∀ rate : ℝ, 0 < rate → ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ (B : ℝ) (K : Lattice → Lattice → ℝ), 0 ≤ B →
      (∀ x y, |K x y| ≤ B * Real.exp (-rate * stepNorm (x - y))) →
      (∀ x y z, K (x + R • z) (y + R • z) = K x y) →
      ∀ x y : Lattice, (∀ j, 2 * |x j - y j| ≤ (R : ℤ)) →
        |planeFold R K ((Periods.square R R).proj x) ((Periods.square R R).proj y) - K x y| ≤
          C * B * Real.exp (-rate * R / 2)

end SigmaModel

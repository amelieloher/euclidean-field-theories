module

public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Statements.Bg.Kernels.Basic
public import SigmaModel.Statements.Exp.Main

/-!
# Bounds of the exponents (paper, L1580-L1658)

The parts of l.exp.weights/differences (local terms), /walks (trace, tangent term, residuals) and
/incoming (tails, polynomials, old smooth errors, old weights). Each statement gives a bound `w o P`
of all exponents of one kind, for every state, with its site norm at any exponent `t` which is fixed
before `L`. `KindBound` lists the conditions on the state. The order of a kind is the power of `g²`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- **Terms of finite range have order two** (l.exp.weights/differences, L1580-L1589):
`b (u⁴ + e^{-c_L M}) + u² ≤ C_L X_*^C g²`. Uses `SquareError`, `FarBounds`, `TermsSmall`. The
logarithm of the Jacobian is `-log(T·q)`, of second order. -/
def LocalTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (t : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ t →
    ForDiskSteps n Cl fun m K r _ _ X => X.KindLe r .loc t (K * X.big ^ m * X.eps ^ 2)

open Classical in
/-- Restricted covariance and defect before contraction (l.obs.window/covariance, L1156–L1175;
l.exp.weights/walks, L1598–L1602). Restrictions keep the entries of the full regional window.
Uses `PrecisionAt` and `WindowBounds`. -/
def RestrictedWindowDomain.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ K _ _ _ X =>
      ∀ (s : StepState n G G') (R : Finset G'),
      let E := X.free s.B s.m
      let d := fun x y : X.freeIn s R => X.T.dist x y
      let W := fun v => Matrix.of fun x y : X.freeIn s R =>
        windowCov X.prec X.T.dist E X.range v x y
      let U := fun v => Matrix.of fun x y : X.freeIn s R =>
        windowDefect X.prec X.T.dist E X.range v x y
      let ε := K * Real.exp (-(X.M : ℝ) / K)
      ε ≤ 1 / 8 ∧ (X.walkC s R).PosDef ∧ (X.walkA s R).PosDef ∧
        IsUnit (1 + U 0) ∧
        (Bg.KernelBound d K⁻¹ (X.walkA s R) K K) ∧
        ∀ v ≥ 0, (W v).PosDef ∧
          Bg.KernelBound d K⁻¹ (W v) (K / (1 + v)) (K / (1 + v)) ∧
          Bg.KernelBound d K⁻¹ (U v) (ε / (1 + v)) (ε / (1 + v))

open Classical in
/-- Absolute matrix walks (l.exp.weights/walks, L1244–L1248, L1604–L1634;
p.count.rotation/continuity, L7066–L7071). Each elementary link pays its own distance weight
before any matrix multiplication. The zeroth inverse term supplies the ordinary chord factors.
The higher inverse terms retain their defect count. Uses `RestrictedWindowDomain` and
`ParentSpread` on the unmarked precision paths. -/
def RestrictedMatrixWalkDomain.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ (m : ℕ) (K : ℝ) _ _ _ X =>
      ∀ (s : StepState n G G') (R : Finset G'),
      let B := wide X.g X.T' X.M 1 R
      B ⊆ s.B → X.IsGood s B →
        let E := X.free s.B s.m
        let T := X.walkT s R
        let abs := fun (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) =>
          Matrix.of fun x y => |D x y| * Real.exp (X.T.dist x y / K)
        let A := abs (X.walkA s R)
        let C := abs (X.walkC s R)
        let U := abs (Matrix.of fun x y : X.freeIn s R =>
          windowDefect X.prec X.T.dist E X.range 0 x y)
        let ε := K * Real.exp (-(X.M : ℝ) / K)
        let h := fun k : ℕ => U ^ k * A
        let N := fun k : ℕ => Matrix.of fun x y : X.freeIn s R =>
          (h k) x y / 2 * ‖(T x : Amb n) - T y‖ ^ 2
        let J := fun k : ℕ => Matrix.of fun x y : X.freeIn s R =>
          (h k) x y * ‖(T x : Amb n) - T y‖
        let a := K * X.big ^ m * X.u ^ 2
        a + K * ε ≤ 1 / 8 ∧
          (∀ x y, Summable fun k => (h k) x y) ∧
          (∀ x, ∑ y, (C * N 0) x y ≤ a) ∧
          (∀ y, ∑ x, (C * N 0) x y ≤ a) ∧
          (∀ x, ∑ y, J 0 x y ≤ K * X.big ^ m * X.u) ∧
          (∀ y, ∑ x, J 0 x y ≤ K * X.big ^ m * X.u) ∧
          ∀ k : ℕ, 1 ≤ k →
            (∀ x, ∑ y, (h k) x y ≤ K * ε ^ k) ∧
            (∀ y, ∑ x, (h k) x y ≤ K * ε ^ k) ∧
            (∀ x, ∑ y, (C * N k) x y ≤ K * ε ^ k) ∧
            (∀ y, ∑ x, (C * N k) x y ≤ K * ε ^ k) ∧
            (∀ x, ∑ y, J k x y ≤ K * ε ^ k) ∧
            (∀ y, ∑ x, J k x y ≤ K * ε ^ k)

open Classical in
/-- Domain of the trace and tangent series (l.exp.weights/walks, L1125–L1152, L1244–L1248,
L1604–L1634). Absolute row bounds persist when every matrix index is restricted to a subset of
the raw blocks. For `walkH` the restricted defect is small by `WindowBounds`; the
parents are close on the precision links by `ParentSpread`. -/
def MatrixWalkConvergence.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X => ∀ s o P,
      let S := X.supp (.term (.mat 2) o P 0)
      S ⊆ s.B → X.IsGood s S → ∀ (R : Finset _) (_ : R ⊆ P) (x : X.freeIn s R),
        let C := X.walkC s R
        let T := X.walkT s R
        ∀ (residual : Bool),
          let H := if residual then X.walkH s R else X.walkA s R
          let N := chordMat H T
          (Summable fun j => |traceTerm C N j x|) ∧
          ∀ z, Summable fun j => |tangentTerm X.b H C N T z j x|

open Classical in
/-- Absolute scalar defect series (l.exp.weights/walks, L1171–L1175, L1598–L1602,
L1616–L1620). Restrict the walks of `WindowLogDet` to the free sites in the retained blocks.
The initial covariance supplies a second denominator in the resolvent integral. -/
def WindowWalkConvergence.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X => ∀ s R (x : X.freeIn s R),
      let E := X.free s.B s.m
      let C := windowCov X.prec X.T.dist E X.range
      let U := windowDefect X.prec X.T.dist E X.range
      let g := fun (j : ℕ) (v : ℝ) => walkDiag (X.freeIn s R) (C v)
        (fun x y => -U v x y) (j + 1) x
      (Summable fun j : ℕ => |walkDiag (X.freeIn s R) kerOne (U 0) (j + 1) x|) ∧
      (∀ j, IntegrableOn (g j) (Set.Ioi 0)) ∧
      Summable fun j => ∫ v in Set.Ioi (0 : ℝ), |g j v|

/-- **Trace and tangent term without a residual** (l.exp.weights/walks, L1591-L1614, L1630-L1634):
the part with `j` insertions has order `2(j+1)`, the sum over `j ≥ 2` has order six. The walks in
the restricted matrices are absolutely summable; inclusion and exclusion leaves the walks which
visit all blocks of `P`, with steps of length at most `2r`. Uses `RestrictedMatrixWalkDomain`
before grouping,
and `CentreBounds` for the angles and means. -/
def MatrixTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (t : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ t →
    ForDiskSteps n Cl fun m K r _ _ X => ∀ j : Fin 3,
      X.KindLe r (.mat j) t (K * X.big ^ m * X.eps ^ (2 * ((j : ℕ) + 1)))

/-- **Walks with a residual** (l.exp.weights/walks, L1616-L1629) are smaller than every fixed power
of `g`: each residual costs `e^{-c_L M}`. The integral over `v` converges because the first factor
`𝖢_v` supplies one more denominator. Uses `RestrictedWindowDomain` and
`RestrictedMatrixWalkDomain` before grouping. -/
def ResidualTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (t : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ t →
    ForStepsForAccuracy n Cl fun A {_} _ {_ _} _ _ _ K r _ _ X =>
      X.KindLe r .res t (K * X.eps ^ A)

/-- Absolute kinetic tail series (l.exp.weights/incoming, L1463–L1466, L1636–L1640).
The real-space root kernels have absolute exponential row sums. Unit spins bound each chord,
including at displacements that wrap or land outside the integration region. -/
def KineticTailConvergence.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X => ∀ s P,
      (∀ e, Summable fun f => |X.tailInSummand s P e f|) ∧
      ∀ e, Summable fun f => |X.tailOutSummand s P e f|

/-- **The kinetic tails** (l.exp.weights/incoming, L1636-L1640) are smaller than every fixed power
of `g`: one displacement exceeds the truncation radius. The fine masks are fixed, the extended
output masks are one. Uses `KineticTailConvergence` for absolute summation over displacement
pairs. -/
def TailTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (t : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ t →
    ForStepsForAccuracy n Cl fun A {_} _ {_ _} _ _ _ K r _ _ X =>
      X.KindLe r .tail t (K * X.eps ^ A)

/-- **The old polynomials** (l.exp.weights/incoming, L1642-L1646): order `2(j+1)` for `P_{j+1,m}`.
On its mask a relative tangent is at most `w u`. Uses `CoefBound`. -/
def PolynomialTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (t : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ t →
    ForDiskSteps n Cl fun m K r _ _ X => ∀ j : Fin 2,
      X.KindLe r (.poly j) t (K * X.big ^ m * X.eps ^ (2 * ((j : ℕ) + 1)))

/-- **The old smooth errors** (l.exp.weights/incoming, L1648-L1656): the amplitude `δ` of the input
times a power of `X_*`. The loads decrease by `L` up to a constant, so the exponent `32` of the
input suffices for every output exponent `t` when `L` is large. Uses `LoadProjection`, `LoadSize`.
-/
def SmoothTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (t : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ t →
    ForDiskSteps n Cl fun m K r δ _ X => X.KindLe r .smooth t (K * X.big ^ m * δ)

/-- **The old signed weights** (l.exp.weights/incoming, L1648-L1658): suprema with site norm at most
the amplitude `κ` of the input times a power of `X_*`. Uses `LoadProjection`, `LoadSize`. -/
def OldLabels.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (t : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ t →
    ForDiskSteps n Cl fun {_} _ {G _} _ _ m K _ _ κ X => ∃ N : Finset G → Finset (EdgeOf G) → ℝ,
      (∀ P J, 0 ≤ N P J) ∧ (∀ P J q, ‖X.K P J q‖ ≤ N P J) ∧
      (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) ∧
      SiteLe X.T' X.M' t (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
        (fun α => N α.1 α.2) (K * X.big ^ m * κ)

/-- The labels with one position: marks, profile differences and chart differences. -/
def StepLabel.IsSingle {G G' : Type} : StepLabel G G' → Prop
  | .old _ _ | .term _ _ _ _ => False
  | _ => True

/-- **Labels with one position** (L1563-L1568, L1578): their supports are connected with bounded
load, and at most `C_L M²` of them meet a given block. In the paper the marks are joined by a tour;
here the general sum over connected families does this (`Joining`). -/
def SingleLabels.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X =>
      (∀ l : StepLabel G G', l.IsSingle →
        X.T'.Connected (X.supp l) ∧ (X.T'.load X.M' (X.supp l) : ℝ) ≤ K) ∧
      ∀ (y : G') (Y : Finset (StepLabel G G')), (∀ l ∈ Y, l.IsSingle ∧ y ∈ X.supp l) →
        (Y.card : ℝ) ≤ K * X.big ^ m

end SigmaModel



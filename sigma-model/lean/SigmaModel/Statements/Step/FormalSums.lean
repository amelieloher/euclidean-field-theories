module

public import SigmaModel.Statements.Step.Formal

/-!
# Absolute sums before regrouping the formal expansion

u.s67.trees, e.step.terms and e.step.pair (L1914–L1933, L1943, L1962–L1963, L2050–L2060).
The bounds on finished series in `FormalBounds` use these sums before collecting coefficients.
-/

@[expose] public section

namespace SigmaModel

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Absolute convergence of the kernel applications in the formal sample and residual
(u.s67.trees, L1904–L1928, L1943, L1962). Uses `Bg.KernelProduct` and `StepOps.SmallOn`.
The scalar products require only finitely many leg pairs at each monomial, since only the pole and
the legs in that monomial can contribute. -/
def FormalVectorSums.Stmt : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (I : FormalInput G G') (c B : ℝ), 0 < c → I.grid.IsLawful →
    Periods.IsCoarse I.grid I.fine I.coarse → I.ops.SmallOn I.grid I.fine I.coarse c B →
      FormalVec.HasKernelSums I.ops.pred (outSpin : G' → FormalVec G G') ∧
      FormalVec.HasKernelSums I.rows I.ref ∧ FormalVec.HasKernelSums I.rows I.fineSpin ∧
      FormalVec.HasKernelSums I.rows' (outSpin : G' → FormalVec G G') ∧
      FormalVec.HasKernelSums I.ops.isoM I.dual ∧
      FormalVec.HasKernelSums (kerT I.full) I.offset ∧
      FormalVec.HasKernelSums I.ops.cov
        (fun y => formalTang (I.ref y) (kerVec (kerT I.full) I.offset y)) ∧
      FormalVec.HasKernelSums I.full I.mean ∧ FormalVec.HasKernelSums I.full I.chart ∧
      FormalVec.HasKernelSums I.ops.avg I.fineSpin ∧
      FormalVec.HasKernelSums (kerT I.ops.isoM)
        (Sum.elim (kerVec I.rows I.fineSpin) fun Y => outSpin Y - I.blockDir Y) ∧
      FormalVec.HasKernelSums (kerT I.ops.isoM) I.carry ∧
      FormalVec.HasKernelSums I.ops.isoN I.dual ∧
      FormalVec.HasKernelSums (kerT I.ops.isoN) (kerVec I.ops.isoN I.dual)

/-- Absolute convergence before grouping paths in the determinant and tangent corrections
(u.s67.trees, L1911–L1924, L1943, L1962). Uses `Bg.KernelProduct` and
`FormalVectorSums`. The joint sums include both paths of a quadratic term. -/
def FormalPrimitiveSums.Stmt : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (I : FormalInput G G') (c B : ℝ), 0 < c → I.grid.IsLawful →
    Periods.IsCoarse I.grid I.fine I.coarse → I.ops.SmallOn I.grid I.fine I.coarse c B →
      (∀ x y, Formal.SummableThrough 7 fun z => I.ops.cov x z • I.radial z y) ∧
      (∀ x, Formal.SummableThrough 7 fun p : G × G × G =>
        (I.ops.cov x p.1 • I.radial p.1 p.2.1) *
          (I.ops.cov p.2.1 p.2.2 • I.radial p.2.2 x)) ∧
      ∀ U ∈ ({I.chart, I.mean} : Set (G → FormalVec G G')), ∀ x,
        (Formal.SummableThrough 7 fun p : G × G × G =>
          (I.prec x p.1 • formalDot (I.ref p.1) (U x)) *
            (I.ops.cov p.1 p.2.1 • (I.prec p.2.2 p.2.1 • formalDot (I.ref p.2.1) (U p.2.2)))) ∧
        Formal.SummableThrough 7 fun p : G × G × G × G × G =>
          (I.prec x p.1 • formalDot (I.ref p.1) (U x)) *
            (I.ops.cov p.1 p.2.1 • I.radial p.2.1 p.2.2.1) *
            (I.ops.cov p.2.2.1 p.2.2.2.1 •
              (I.prec p.2.2.2.2 p.2.2.2.1 • formalDot (I.ref p.2.2.2.1) (U p.2.2.2.2)))

/-- Absolute summability of the old polynomial terms before the displacement sum (the corrected statement,
L1917, L1943, L1962). Uses the real coefficient bounds of `InBox` and `FormalVectorSums`. -/
def FormalPolynomialSums.Stmt : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (I : FormalInput G G') (c B : ℝ) (σ : ℕ × ℕ → ℝ), 0 < c →
    (∀ p, 0 < σ p) → I.grid.IsLawful → Periods.IsCoarse I.grid I.fine I.coarse →
    I.ops.SmallOn I.grid I.fine I.coarse c B → InBox σ (fun _ => B) I.poly →
      ∀ o p, p ∈ polyOrders → Formal.SummableThrough 7
        (fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r • I.polyAt o r)

end SigmaModel


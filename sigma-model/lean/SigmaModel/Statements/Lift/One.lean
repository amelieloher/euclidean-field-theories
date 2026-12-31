module

public import SigmaModel.Statements.Lift.Expansion
public import SigmaModel.Statements.Lift.Uncut
public import SigmaModel.Statements.Lift.History

/-!
# One observation: exact properties, edge estimate and defect

p.lift.one/construct, L3989–L4020; p.lift.one/edge, L3991–L3992 and
L4044–L4048; p.lift.one/error, L3993–L3995 and L4058–L4069.
The field throughout is `LiftStepData.kernel`, including its uncut version used in Section 11.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
namespace SigmaModel

/-- A smooth coefficient matrix on the product of spheres, in the ambient convention of FormCalc. -/
def LiftSmoothKernel {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} (U : LiftKernel X Y n) : Prop :=
  ∃ F : ((X → Amb n) × (Y → Amb n)) → Matrix (LiftLabel X n) (LiftLabel Y n) ℝ,
    ContDiff ℝ ∞ F ∧ ∀ q V, F (Bg.ambientConfig q, Bg.ambientConfig V) = U q V

/-- The local step in a compatible torus. The period condition here is just the size
of the patches used for gluing, before the stronger statistical margin is imposed. -/
def LiftPatchPeriod {n L : ℕ} (D : LiftStepData n L) (X : TorusChain) (i : ℕ) : Prop :=
  Periods.IsCoarse D.grid (X.per i) (X.per (i + 1)) ∧
    (X.per i).Long (Real.log D.strength ^ 30)

/-- p.lift.one/construct, preservation and equivariance (L3990, L4003–L4014).
All labels use one cutoff. Input: `LiftInverseFrame`, the invariance of the
local action, and the exact finite row sums of the compensated prediction. -/
def LiftOneEquivariance.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ) (J : ℕ),
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef) →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    ∀ q V,
      (∀ (a : Bg.RotPlane n → ℝ) (x : LiftLabel (X.Grp i) n),
        (D.kernel X i q V *ᵥ fun Y => a Y.2) x = a x.2) ∧
      ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (X.Grp (i + 1)) n → ℝ),
        D.kernel X i (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B =
          liftConj r (D.kernel X i q V *ᵥ B)

/-- p.lift.one/construct, horizontal correction (L3997–L3998 and L4009–L4014).
The projection of the correction to the vertical rotations is zero even after cutoff. -/
def LiftOneHorizontal.Stmt : Prop :=
  ∀ {n L : ℕ} [NeZero L] (D : LiftStepData n L) (φ : ℝ → ℝ),
    2 ≤ L → D.grid = ordinaryGrid φ L → Real.exp 1 < D.strength →
    2 * (L : ℝ) ≤ Real.log D.strength ^ 14 →
    (∀ q V x (α : LiftLabel ((liftAux L D.strength).Grp 1) n),
      ∃ u : Amb n, inner ℝ (q x : Amb n) u = 0 ∧ ∀ τ,
        D.uncutCorrection q V (x, τ) α = liftPlaneCoord τ (Bg.spinGenerator (q x) u)) ∧
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n),
    ∀ (x : X.Grp i) (α : LiftLabel (X.Grp (i + 1)) n),
      let P := liftPlaneKernel (n := n) (foldKernel (X.per i).lift (X.per (i + 1)).proj
        (liftTruncatedPred D.grid D.covariance (Real.log D.strength)))
      ∃ u : Amb n, inner ℝ (q x : Amb n) u = 0 ∧ ∀ τ,
        (D.kernel X i q V - P) (x, τ) α = liftPlaneCoord τ (Bg.spinGenerator (q x) u)

/-- p.lift.one/construct, range of the uncut correction (L4016–L4019).
The scalar and vector patch statements apply after chart substitution. -/
def LiftUncutRange.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ) (J : ℕ),
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef) →
    let X := liftAux L D.strength
    let s := Real.log D.strength
    ∀ (Y : LiftLabel (X.Grp 1) n) (x : LiftLabel (X.Grp 0) n),
      (s ^ 11 < X.liftParentDist D.grid 0 x.1 Y.1 →
        ∀ q V, D.uncutCorrection q V x Y = 0) ∧
      ∀ (e : Sph n) (q q' : Config (X.Grp 0) n) (V V' : Config (X.Grp 1) n),
        D.chart.IsCoherent e V → D.chart.IsCoherent e V' →
        Set.EqOn q q' {y | X.liftParentDist D.grid 0 y Y.1 ≤ s ^ 11} →
        Set.EqOn V V' {Z | (L : ℝ) * (X.per 1).dist Z Y.1 ≤ s ^ 11} →
        D.uncutCorrection q V x Y = D.uncutCorrection q' V' x Y

/-- p.lift.one/construct, range and argument dependence after cutoff (L3990, L4018–L4020).
A wrapped argument belongs to the patch according to its quotient distance. -/
def LiftOneRange.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ) (J : ℕ),
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef) →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    let s := Real.log D.strength
    ∀ x Y,
      (s ^ 18 < X.liftParentDist D.grid i x.1 Y.1 → ∀ q V, D.kernel X i q V x Y = 0) ∧
      ∀ (q q' : Config (X.Grp i) n) (V V' : Config (X.Grp (i + 1)) n),
        Set.EqOn q q' {y | (X.per i).dist x.1 y ≤ s ^ 18} →
        Set.EqOn V V' {Z | X.liftParentDist D.grid i x.1 Z ≤ s ^ 18} →
        D.kernel X i q V x Y = D.kernel X i q' V' x Y

/-- p.lift.one/construct, smoothness and one coefficient derivative order
(L3995, L4016–L4020). In the common `Bg.ModerateRot` quantifier order,
the exponent is fixed before J and the choice of the local remainder.
The cutoff of L4020 reads the output chords at the scale of the next strength. In the paper the two strengths
belong to consecutive steps, so that their quotient is bounded; `Q` is this bound, as in `LiftErrorGrowth`.
Uses `LiftUncutSmooth` on each completion and `LiftChords` for the smooth squared cutoffs. -/
def LiftOneSmooth.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C Q : ℝ), 0 < c → c ≤ C → 1 ≤ Q →
    ∀ r : ℕ, ∃ E : ℕ, ∀ (J : ℕ) (Cjet : ℕ → ℝ),
    ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
    D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    D.strength ≤ Q * D.nextStrength → D.nextStrength ≤ Q * D.strength →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
      let I := X.Grp i ⊕ X.Grp (i + 1)
      LiftSmoothKernel (D.kernel X i) ∧
      ∀ (w : LocWord I n), w.length = r → w.IsUnit →
        ∀ x Y (q : Config I n),
          |locWordDeriv w (fun v => D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x Y) q| ≤
            K * D.strength ^ E

/-- p.lift.one/edge, L3991–L3992 and L4044–L4048. Distances in the sum are in
output units. Inputs: `LiftVelocityExpansion`, `LiftOneEquivariance`, the chord
weights and the path bound. The leading constant and chord rate precede J. -/
def LiftOneEdge.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
    ∀ (J : ℕ) (Cjet : ℕ → ℝ), ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    ∀ q V (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i),
      let T := X.per i
      let T' := X.per (i + 1)
      let parent := T.blockOf D.grid T' x
      let P := liftPlaneKernel (n := n) (foldKernel T.lift T'.proj (D.grid.pred D.covariance))
      let z := min (Real.log D.strength)
        (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V)
      let G := liftSpatialGrad T'.step (fun Y (_ : Unit) => liftAtSite B Y)
      ‖liftAtSite ((D.kernel X i q V - P) *ᵥ B) x‖ ≤
        K * spinNoise D.strength * z *
          ∑ e : EdgeOf (X.Grp (i + 1)), (1 + T'.dist parent e.1)⁻¹ ^ 10 * ‖G e ()‖

end SigmaModel



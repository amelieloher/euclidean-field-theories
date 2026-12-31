module

public import SigmaModel.Defs.Lift.Moments
public import SigmaModel.Statements.Lift.Error
public import SigmaModel.Statements.Bg.Lp.TwistedMoments

/-!
# The offset tensor and spatial-sum moments

e.lift.offset (L4086–L4109); l.lift.moments (L4075–L4081, L4111–L4133).
Parameter differentiation is at fixed output coefficients. After differentiation,
`LocHistoryKernels` allows the realised future array as a parameter of the reverse law.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal
namespace SigmaModel

/-- Zero sums in each slot of the tensor, L4086–L4094. -/
def LiftOffsetCancels {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : ℕ) (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) : Prop :=
  ∀ (h : ℕ) (τ : Bg.RotPlane n) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n),
    let M := fun Y (Z : Fin h → X.Grp (i + 1)) => X.liftOffsetTensor g b β i U τ Y Z q V
    (∀ Z, ∑ Y, M Y Z = 0) ∧
    ∀ Y Z j, ∑ y, M Y (Function.update Z j y) = 0

/-- e.lift.offset, exact cancellations (L4086–L4094).
Inputs: `LiftOneEquivariance`, the rotation action on the conditional density
and the commutator of the simultaneous rotation with the same-plane fields. -/
def LiftOffsetZeros.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain),
      X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
      ∀ i < J, ∀ (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n), LiftSmoothKernel U →
      (∀ q V (a : Bg.RotPlane n → ℝ) x, (U q V *ᵥ fun Y => a Y.2) x = a x.2) →
      (∀ q V (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (X.Grp (i + 1)) n → ℝ),
        U (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B = liftConj r (U q V *ᵥ B)) →
      LiftOffsetCancels X g b β i U

/-- The two regions of the weighted offset sum and their union. -/
inductive LiftOffsetRegion where
  | near
  | far
  | all

/-- e.lift.offset, L4096–L4109. Split the estimate at the same cutoff for near and far offsets.
The near part uses `LiftOneError` and difference derivatives under the density ratio,
and the far part uses `LocDerivativeFar` and `LiftOneRange`.
Smoothness gives measurability of all entries in the sum. -/
def LiftOffsetEstimate (region : LiftOffsetRegion) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass),
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
    LocRegularRules K φ L A C_L σpoly → 0 < c → c ≤ C →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ Dcut : ℕ, 1 ≤ Dcut → LocDerivativeFar.AtExponent Dcut →
    ∀ (p a : ℝ) (h : ℕ), 1 ≤ p → 0 < a → 1 ≤ h →
    ∃ M : ℝ, 0 < M ∧
    ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ) (Cerror : ℝ), 0 < Cerror →
    ∃ W P₀ : ℝ, 0 < W ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      ∀ (i : Fin J), i.val < m₀ → ∀ (D : LiftStepData n L),
        D.Matches K b κ Cfree i → D.IsLocal φ A F σpoly C_L d Cjet →
        D.order = Jorder → D.upper = C →
        (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
        (∀ (α : LiftLabel (X.Grp (i.val + 1)) n),
          let z := fun q : X.LocHistory J n =>
            X.liftError K.grid b β i (D.kernel X i) (Pi.single α 1) (q i.castSucc) (q i.succ)
          MemLp z (ENNReal.ofReal (2 * p)) μ ∧
          eLpNorm z (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (Cerror * (b i) ^ (-M))) →
        let included := fun z : Fin h → X.Grp (i.val + 1) =>
          match region with
          | .near => X.liftOffsetRadius i z ≤ (b i) ^ (Dcut + 3)
          | .far => (b i) ^ (Dcut + 3) < X.liftOffsetRadius i z
          | .all => True
        ∀ τ, X.liftOffsetNormOn K.grid b β i (D.kernel X i) τ h (2 * p) included ≤
          ENNReal.ofReal (W * (b i) ^ (-a))

/-- e.lift.offset near part (L4100–L4104), by bounded changes of density and finite differences. -/
def LiftOffsetNear.Stmt : Prop := LiftOffsetEstimate .near

/-- e.lift.offset far part (L4106–L4109), by separated derivatives of the same action. -/
def LiftOffsetFar.Stmt : Prop := LiftOffsetEstimate .far

/-- e.lift.offset full bound (L4096–L4099), the disjoint sum of the two regions. -/
def LiftOffsetBound.Stmt : Prop := LiftOffsetEstimate .all

/-- l.lift.moments, differentiated normalization (L4111–L4117).
`Bg.TwistedMoments.Normalization` applies to the reverse law at fixed output. Smooth
coefficient arrays on the finite spin product give integrability of each iterate. -/
def LiftTwistedNormalization.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain),
      X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
      ∀ i < J, ∀ (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n), LiftSmoothKernel U →
      ∀ (a : LiftLabel (X.Grp (i + 1)) n → ℝ) (V : Config (X.Grp (i + 1)) n) (p : ℕ),
        let score := X.liftError g b β i U a
        let twist := fun F q v => liftAlong U a F q v - score q v * F q v
        let F := fun q => (twist^[p + 1] (fun _ _ => 1)) q V
        let π := X.locBelow g b β i V
        Integrable F π ∧ (∫ q, F q ∂π) = 0

/-- l.lift.moments, L4117–L4128. Bound each differentiated score by two increments
of the realised coefficients. Inputs: `LiftOffsetZeros`, `Bg.MixedNorm.ThreeFactorBound`
and a translated shortest path in the output. -/
def LiftMomentDerivative.Stmt : Prop :=
  ∀ (n : ℕ) (h : ℕ), 3 ≤ n → 1 ≤ h → ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain)
      (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (p : ℝ),
      X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) → 1 ≤ p → LiftSmoothKernel U →
      LiftOffsetCancels X g b β i U →
      let μ := X.locHistoryLaw (n := n) g b β J
      ∀ (T : ℝ) (τ : Bg.RotPlane n) (a : X.LocHistory J n → X.Grp (i.val + 1) → ℝ),
      0 ≤ T → X.liftOffsetNorm g b β i U τ h (2 * p) ≤ ENNReal.ofReal T →
      X.IsLocFuture (i.val + 1) a → (∀ q x, |a q x| ≤ 1) →
      let da := liftSpatialGrad (X.per (i.val + 1)).step (fun x q => a q x)
      let aτ := fun q (α : LiftLabel (X.Grp (i.val + 1)) n) =>
        if α.2 = τ then a q α.1 else 0
      let F := fun q =>
        ((liftAlong U (aτ q))^[h] (X.liftError g b β i U (aτ q))) (q i.castSucc) (q i.succ)
      (∀ e, MemLp (da e) (ENNReal.ofReal (4 * p)) μ) →
      MemLp F (ENNReal.ofReal p) μ ∧
        eLpNorm F (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C * T * Bg.MixedNorm.squareNorm μ (4 * p) da ^ 2)

/-- l.lift.moments, L4076–L4080 and L4129–L4133. The tolerance ε is the common
offset bound at order 2p, obtained from `LiftOffsetBound` at power pa.
`LiftTwistedNormalization` and `Bg.TwistedMoments.Expansion` give the moment
identity after inserting the future array. Sum over fixed planes only after
estimating the scalar coefficients. -/
def LiftMoments.Stmt : Prop :=
  ∀ (n p : ℕ), 3 ≤ n → 2 ≤ p → Even p → ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain)
      (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n),
      X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
      LiftSmoothKernel U → LiftOffsetCancels X g b β i U →
      let μ := X.locHistoryLaw (n := n) g b β J
      ∀ (ε T : ℝ) (a : X.LocHistory J n → LiftLabel (X.Grp (i.val + 1)) n → ℝ),
        0 ≤ ε → ε ≤ 1 → 0 ≤ T →
        (∀ h, 1 ≤ h → h < p → ∀ τ,
          X.liftOffsetNorm g b β i U τ h (2 * p) ≤ ENNReal.ofReal ε) →
        X.IsLocFuture (i.val + 1) a → (∀ q x, ‖liftAtSite (a q) x‖ ≤ T) →
        let da := liftSpatialGrad (X.per (i.val + 1)).step (fun x q => liftAtSite (a q) x)
        let z := fun q => X.liftError g b β i U (a q) (q i.castSucc) (q i.succ)
        MemLp z (ENNReal.ofReal p) μ ∧ (∀ e, MemLp (da e) (ENNReal.ofReal (4 * p)) μ) ∧
          eLpNorm z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
            (C * ε ^ (1 / (p : ℝ)) * (T + Bg.MixedNorm.squareNorm μ (4 * p) da))

/-- l.lift.moments, L4079 and L4119–L4129. At moment two the sole normalized
correction has two differences and the supremum of the coefficients drops out. -/
def LiftMomentsSecond.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain)
      (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n),
      X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
      LiftSmoothKernel U → LiftOffsetCancels X g b β i U →
      let μ := X.locHistoryLaw (n := n) g b β J
      ∀ (ε T : ℝ) (a : X.LocHistory J n → LiftLabel (X.Grp (i.val + 1)) n → ℝ),
        0 ≤ ε → 0 ≤ T →
        (∀ τ, X.liftOffsetNorm g b β i U τ 1 2 ≤ ENNReal.ofReal ε) →
        X.IsLocFuture (i.val + 1) a → (∀ q x, ‖liftAtSite (a q) x‖ ≤ T) →
        let da := liftSpatialGrad (X.per (i.val + 1)).step (fun x q => liftAtSite (a q) x)
        let z := fun q => X.liftError g b β i U (a q) (q i.castSucc) (q i.succ)
        MemLp z 2 μ ∧ (∀ e, MemLp (da e) 4 μ) ∧
          eLpNorm z 2 μ ≤ ENNReal.ofReal (C * Real.sqrt ε * Bg.MixedNorm.squareNorm μ 4 da)

end SigmaModel


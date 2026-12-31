module

public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Statements.Lift.Uncut
public import SigmaModel.Statements.Lift.UncutEquivariance
public import SigmaModel.Defs.Pin.Primitive

/-! l.pin.local/bounds and l.pin.local/error, L4372–L4395 and L4517–L4572.
The corrected statements apply to the explicit cut lift and the same auxiliary vector inverse. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal
namespace SigmaModel

/-- The maximum of labelwise Lᵖ norms, with the empty maximum zero. -/
noncomputable def pinSup {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (F : I → Ω → E) : ℝ≥0∞ :=
  Finset.univ.sup fun x => eLpNorm (F x) (ENNReal.ofReal p) μ

/-- The local horizontal, alternating coefficients, including dependence on both spin patches.
PinPatchTensor gives this property for the formula of L4523. -/
def PinPatchCoefficients {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) : Prop :=
  let s := Real.log D.strength
  ∀ S,
    (∀ q V, PinAlternating (D.pinLocalTensor order X i q V S) ∧
      PinHorizontal q (D.pinLocalTensor order X i q V S)) ∧
    ∀ x y,
      PinSmooth (fun r : Config (X.Grp i ⊕ X.Grp (i + 1)) n =>
        D.pinLocalTensor order X i (r ∘ Sum.inl) (r ∘ Sum.inr) S x y) ∧
      (∀ q V, s ^ 13 < (X.per i).dist x.1 y.1 →
        D.pinLocalTensor order X i q V S x y = 0) ∧
      (∀ q V, (match S with
        | .inl a => s ^ 22 < X.liftParentDist D.grid i x.1 a.1
        | .inr (a, b) => s ^ 22 <
            max (X.liftParentDist D.grid i x.1 a.1) (X.liftParentDist D.grid i x.1 b.1)) →
        D.pinLocalTensor order X i q V S x y = 0) ∧
      ∀ q q' V V',
        Set.EqOn q q' {z | (X.per i).dist x.1 z ≤ s ^ 22} →
        Set.EqOn V V' {z | X.liftParentDist D.grid i x.1 z ≤ s ^ 22} →
        D.pinLocalTensor order X i q V S x y = D.pinLocalTensor order X i q' V' S x y

/-- l.pin.local/bounds, L4517–L4522. On coherent pairs the uncut tensor
alternates, has the stated diameter bound, and agrees on patches translated by whole blocks.
The poles for the two completions can differ. Inputs: `LiftUncutRange`, `LiftVectorPatch`,
`LiftUncutSmooth`, and translation invariance of the folded action and free covariance. -/
def PinUncutLocal.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ), 0 < Bpoly → 0 < c → c ≤ C →
    ∀ (J J' : ℕ) (Cjet : ℕ → ℝ), ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    let X := liftAux L D.strength
    let s := Real.log D.strength
    ∀ (S : PinSource (X.Grp 1) n),
      (∀ e q V, LiftCoherentPair D e q V → PinAlternating (D.pinUncutTensor J' q V S)) ∧
      ∀ (x y : LiftLabel (X.Grp 0) n),
        (s ^ 13 < D.pinDiameter S x.1 y.1 → ∀ e q V, LiftCoherentPair D e q V →
          D.pinUncutTensor J' q V S x y = 0) ∧
        ∀ (Z : X.Grp 1) (e e' : Sph n) (q q' : Config (X.Grp 0) n) (V V' : Config (X.Grp 1) n),
          LiftCoherentPair D e q V → LiftCoherentPair D e' q' V' →
          let a := (X.per 0).proj (D.grid.mat *ᵥ (X.per 1).lift Z)
          (∀ u, (X.per 0).dist x.1 u ≤ s ^ 13 → q' (u + a) = q u) →
          (∀ Y, X.liftParentDist D.grid 0 x.1 Y ≤ s ^ 13 → V' (Y + Z) = V Y) →
          D.pinUncutTensor J' q' V' (pinSourceShift Z S) (x.1 + a, x.2) (y.1 + a, y.2) =
            D.pinUncutTensor J' q V S x y

/-- l.pin.local/bounds, L4391 and L4517–L4526. Inputs: `PinUncutLocal`,
`LiftUncutSmooth` and the shared smooth cutoff. The same completion is used for every source.
Local agreement gives skew symmetry and the smooth extension, which also gives measurability. -/
def PinPatchTensor.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ),
    ∀ (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ), 0 < Bpoly → 0 < c → c ≤ C →
    ∀ (J J' : ℕ) (Cjet : ℕ → ℝ), ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
    PinPatchCoefficients D J' X i

/-- l.pin.local/bounds, L4528–L4531. The tensor coefficient has zero sum in
each outgoing site at fixed planes. `PinBracketConstants` and `LiftUncutEquivariance`
give the uncut bracket sums. The chart, linear inverse, cutoff and folding are common
to the sources. The cut bracket sums use `LiftOneEquivariance`. -/
def PinPatchZeroSums.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ),
    ∀ (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ), 0 < Bpoly → 0 < c → c ≤ C →
    ∀ (J J' : ℕ) (Cjet : ℕ → ℝ), ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
    ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n),
    ∀ (a b : Bg.RotPlane n) (Y Z : X.Grp (i + 1)),
      (∀ x y, (∑ u, D.pinLocalTensor J' X i q V (.inr ((u, a), (Z, b))) x y) = 0 ∧
        (∑ v, D.pinLocalTensor J' X i q V (.inr ((Y, a), (v, b))) x y) = 0) ∧
      (∀ x, (∑ u, pinSource (D.kernel X i) q V (.inr ((u, a), (Z, b))) x) = 0 ∧
        (∑ v, pinSource (D.kernel X i) q V (.inr ((Y, a), (v, b))) x) = 0)

/-- The nonnegative majorants in L4379–L4380. There is one row sum for each term.
The radius and estimates apply on the actual quotient torus. -/
def PinLocalMajorized {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (B : ℝ) : Prop :=
  let G := X.Grp (i + 1)
  let s := Real.log D.strength
  ∃ (W : X.Grp i → G → ℝ≥0) (W₂ : X.Grp i → EdgeOf G → EdgeOf G → ℝ≥0),
    (∀ x, (∑ Y, (W x Y : ℝ)) ≤ B) ∧ (∀ x, (∑ e, ∑ f, (W₂ x e f : ℝ)) ≤ B) ∧
    ∀ q V (hT : PinPair G n), PinAlternating hT.2 → ∀ x,
      let wh := ∑ Y, (W x Y : ℝ) * ‖liftAtSite hT.1 Y‖
      let wt := ∑ e, ∑ f, (W₂ x e f : ℝ) * ‖pinMixedGrad (X.per (i + 1)) hT.2 e f‖
      (∑ y, ‖pinBlock (D.pinLocal order X i q V hT.1 hT.2) x y‖) ≤
        spinNoise D.strength ^ 2 * (wh + wt) ∧
      (X.LiftGood D.grid D.strength D.nextStrength i (X.liftBlocks D.grid i x (s ^ 25)) q V →
        ‖liftAtSite (pinBracketTwo (D.kernel X i) hT.2 q V) x‖ ≤ wt)

/-- l.pin.local/bounds, L4528–L4537. For each plane pair a kernel with two zero
marginals can be summed against its two differences from an arbitrary base site. -/
def PinDoubleDifference.Stmt : Prop :=
  ∀ (G : Type) [Fintype G] (K T : G → G → ℝ) (o : G),
    (∀ y, ∑ z, K y z = 0) → (∀ z, ∑ y, K y z = 0) →
    (∑ y, ∑ z, K y z * T y z) =
      ∑ y, ∑ z, K y z * (T y z - T y o - T o z + T o o)

/-- l.pin.local/bounds, L4389–L4394 and L4528–L4549. PinPatchTensor,
PinPatchZeroSums, PinDoubleDifference, PinRotationSourceAffine and PinTensorLeading
supply the bounds.
The structural row bound precedes both inverse orders, which can affect the threshold. -/
def PinLocalBounds.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ),
    ∀ (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ B : ℝ, 0 < B ∧
    ∀ (J J' : ℕ) (Cjet : ℕ → ℝ), ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
    PinLocalMajorized D J' X i B

/-- Coefficientwise physical residual before the outgoing amplitudes are inserted (L4555). -/
noncomputable def TorusChain.pinResidual {n L J : ℕ} [NeZero L] (X : TorusChain)
    (D : ℕ → LiftStepData n L) (order : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (i : Fin J) (q : X.LocHistory J n) (S : PinSource (X.Grp (i.val + 1)) n) (x : X.Grp i) :
    Amb n :=
  let U := X.pinConditionalAction g b β i (q i.succ)
  let C := fun r => (D i).pinLocalTensor order X i r (q i.succ) S
  let F := pinSource ((D i).kernel X i) (q i.castSucc) (q i.succ) S
  liftGenerator (F - pinDiv U C (q i.castSucc)) x (q i.castSucc x)

/-- l.pin.local/error, L4551–L4557. On the good patch the cutoffs are one
through first order. `PinUncutLocal`, `LiftGluing` and `PinTensorResidual` transfer the
uncut divergence. The transition score cancels when the input action is changed. -/
def PinGoodPatchResidual.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∀ a : ℝ, 0 < a → ∃ J₀ J'₀ : ℕ, ∀ J ≥ J₀, ∀ J' ≥ J'₀, ∀ Cjet : ℕ → ℝ,
    ∃ Kerror b₀ : ℝ, 0 < Kerror ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
    let s := Real.log D.strength
    ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (x : X.Grp i),
    X.LiftGood D.grid D.strength D.nextStrength i (X.liftBlocks D.grid i x (s ^ 25)) q V →
    ∀ (U : Config (X.Grp i) n → ℝ), PinSmooth U → ∀ S,
      let C := fun r => D.pinLocalTensor J' X i r V S
      let action := fun r => U r -
        Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) i r V)
      let score := fun a => liftBasisDeriv a (U - spinActionFold (X.per i) D.localAction) q
      let F := pinSource (D.kernel X i) q V S
      ‖liftGenerator (F - pinDiv action C q) x (q x)‖ ≤
        Kerror * (spinNoise D.strength * D.strength ^ (-a - 3) +
          ∑ y, ‖pinBlock (C q) y x‖ * ‖liftAtSite score y‖)

/-- l.pin.local/error, L4551–L4569. PinGoodPatchResidual and the actual local action score
give the good-patch estimate. LocChords and smooth coefficient bounds give the complement.
The chord moments require a large dyadic L, after n, the bump, and the form data.
The finite sum includes MemLp so it can be contracted with future weights by Hölder. -/
def PinLocalResidual.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
    LocRegularRules K φ L A C_L σpoly →
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c → c ≤ C →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → ∀ p a : ℝ, 2 ≤ p → 0 < a →
    ∃ J₀ J'₀ : ℕ, ∀ Jorder ≥ J₀, ∀ J' ≥ J'₀, ∀ Cjet : ℕ → ℝ,
    ∀ Cscore : ℝ, 0 < Cscore →
    ∃ Kerror P₀ : ℝ, 0 < Kerror ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
    ∀ D : ℕ → LiftStepData n L,
    LiftProductFamily D K φ A F σpoly C_L d c C Jorder m₀ Cjet b κ Cfree →
    let X := rectChain t w
    (∀ j < m₀, SpinScoreLe K X β b j (D j).localAction
      (2 * p).toNNReal (Cscore * (b j) ^ (-a - 2))) →
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    ∀ (i : Fin J), i.val < m₀ → ∀ x,
      (∀ S, MemLp (fun q => X.pinResidual D J' K.grid b β i q S x) (ENNReal.ofReal (2 * p)) μ) ∧
      (∑ S, eLpNorm (fun q => X.pinResidual D J' K.grid b β i q S x)
        (ENNReal.ofReal (2 * p)) μ) ≤ ENNReal.ofReal (Kerror * (b i) ^ (-a))

/-- l.pin.local/error, L4388 and L4571. Holds with the outgoing future already fixed
when taking the derivative. Hölder uses 2p in both factors, including MemLp. -/
def PinLocalError.Stmt : Prop :=
  ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] (n : ℕ) (μ : Measure Ω)
    (p : ℝ) (ε : ℝ≥0∞), 1 ≤ p → ε < ⊤ →
    ∀ (r : I → Ω → Amb n) (h : I → Ω → ℝ),
      (∀ S, MemLp (r S) (ENNReal.ofReal (2 * p)) μ) →
      (∀ S, MemLp (h S) (ENNReal.ofReal (2 * p)) μ) →
      (∑ S, eLpNorm (r S) (ENNReal.ofReal (2 * p)) μ) ≤ ε →
      let f := fun q => ∑ S, h S q • r S q
      MemLp f (ENNReal.ofReal p) μ ∧
        eLpNorm f (ENNReal.ofReal p) μ ≤ ε * pinSup μ (2 * p) h

end SigmaModel


module

public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Defs.Cluster.Grid

/-! t.pin.primitive, t.pin.primitive/identity and t.pin.primitive/bounds
(L4577–L4596, L4683–L4710). Explicit orders are retained for the corrected statement. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal Matrix NNReal
namespace SigmaModel

/-- A smooth, future-measurable unit array of rotations fixing the observation.
Outside S, its coefficients vanish even on exceptional histories. -/
def PinStart {n J : ℕ} (X : TorusChain) (k : Fin (J + 1)) (S : Set (X.Grp k))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) : Prop :=
  X.IsLocFuture k.val A ∧
  (∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) ∧
  (∀ q x, ‖liftAtSite (A q) x‖ ≤ 1 ∧ liftGenerator (A q) x (q k x) = 0) ∧
  ∀ q a, a.1 ∉ S → A q a = 0

/-- Labelwise support of a vector of coefficients, tested on actual site labels. -/
def PinOneSupport {G : Type} {n : ℕ} (S : Set G) (f : LiftLabel G n → ℝ) : Prop :=
  ∀ a, a.1 ∉ S → f a = 0

/-- Labelwise support of a tensor, tested in both indices. -/
def PinTwoSupport {G : Type} {n : ℕ} (S : Set G)
    (f : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) : Prop :=
  ∀ a b, a.1 ∉ S ∨ b.1 ∉ S → f a b = 0

/-- Level i cells whose full microscopic descendants lie within the collar. -/
def TorusChain.pinInside (X : TorusChain) (g : ℕ → StepGrid) (i : ℕ)
    (Q : Set (X.Grp 0)) : Set (X.Grp i) :=
  {x | X.pinDescendants g i {x} ⊆ Q}

/-- A path of labels through successive lifts or one-step copies. The nonzero
coefficients are tested at the supplied history, in every possible plane. -/
def TorusChain.PinPath {n L J : ℕ} [NeZero L] (X : TorusChain) (R : PinRun n L)
    (q : X.LocHistory J n) (l k : ℕ) (x : ∀ i, X.Grp i) : Prop :=
  ∀ i ∈ Finset.Ico l k,
    (∃ a b, X.liftHistoryStep R.lift q i (x i, a) (x (i + 1), b) ≠ 0) ∨
      (X.per i).blockOf (R.grid i) (X.per (i + 1)) (x i) = x (i + 1)

/-- Coefficient support and the path enlargement in L4587 and L4699. -/
def PinRangeAt {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain) (B : ℕ → ℝ)
    (k : Fin (J + 1)) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (S : Set (X.Grp k)) (C : ℝ) : Prop :=
  let ell := fun i : ℕ => (L : ℝ) ^ i
  let sig := fun i => 1 + Real.log (B i)
  let Q := X.pinNear R.grid k S (C * ell k * sig k ^ 30)
  ∀ q,
    (∀ (i : Fin J), i.val < k.val →
      PinOneSupport (X.pinInside R.grid i Q) (R.error X k A i q) ∧
      PinTwoSupport (X.pinInside R.grid i Q) (R.tensor X k A i q)) ∧
    ∀ (l j : ℕ), l ≤ j → j ≤ k.val → ∀ (x : ∀ i, X.Grp i), X.PinPath R q l j x →
      (if h : j = k.val then cast (congrArg X.Grp h) (x j) ∈ S else
        if hj : j < J then
          let i : Fin J := ⟨j, hj⟩
          (∃ a, R.error X k A i q (x j, a) ≠ 0) ∨
          (∃ a b t, R.tensor X k A i q (x j, a) (t, b) ≠ 0)
        else False) →
      ∀ i ∈ Finset.Icc l j, x i ∈ X.pinInside R.grid i Q

/-- Microscopic support sufficient for restriction to Q in L4710.
This condition can be tested on the lifted coefficients at all histories. -/
def PinFits {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain)
    (k : Fin (J + 1)) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (Q : Set (X.Grp 0)) : Prop :=
  ∀ q, PinOneSupport Q (X.pinProduct R.lift 0 k q *ᵥ A q) ∧
    ∀ (i : Fin J), i.val < k.val →
      PinOneSupport Q (X.pinProduct R.lift 0 i q *ᵥ R.error X k A i q) ∧
      PinTwoSupport Q (liftTensor (X.pinProduct R.lift 0 i q) (R.tensor X k A i q))

/-- The conditional adjoint identity on the closed exterior graph. Restrict to a finite
box of the microscopic torus using FormCalc.boxCls and the prescribed conditional measure. -/
def PinConditionalIdentity {n L J : ℕ} [NeZero L] {t w : ℕ → ℕ}
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] (R : PinRun n L) (k : Fin (J + 1))
    (A : (rectChain t w).LocHistory J n → LiftLabel ((rectChain t w).Grp k) n → ℝ) : Prop :=
  let X := rectChain t w
  let F := X.pinHatOne R.lift R.grid R.strength k A
  let V := fun q => ∑ i : Fin J, if i.val < k.val then
    X.pinHatTwo R.lift R.grid R.strength i (R.tensor X k A i) q else 0
  let E := fun q => ∑ i : Fin J, if i.val < k.val then
    X.pinHatOne R.lift R.grid R.strength i (R.error X k A i) q else 0
  ∀ Q : Finset (Site (t 0) (w 0)), PinFits R X k A Q →
    ∀ᵐ η ∂torusLaw R.beta (t 0) (w 0) n,
      let ν := condLaw R.beta Q η
      let f := FormCalc.boxCls R.beta Q F η
      let v := FormCalc.boxCls R.beta Q V η
      let e := FormCalc.boxCls R.beta Q E η
      FormCalc.IsClass f (FormCalc.boxArr Q F η) ∧
      FormCalc.IsClass v (FormCalc.boxArr Q V η) ∧
      FormCalc.IsClass e (FormCalc.boxArr Q E η) ∧
      Bg.GraphAdjoint (FormCalc.extGraph ℝ ν (fun _ => 1) 1) v (f - e)

/-- A square of microscopic side L^j at a supplied translate. Wrapped copies use
the quotient map, so the condition also allows a square filling the period. -/
def PinInSquare {n L : ℕ} (X : TorusChain) (R : PinRun n L)
    (k j : ℕ) (S : Set (X.Grp k)) : Prop :=
  ∃ o : Lattice, X.pinDescendants R.grid k S ⊆
    (X.per 0).proj '' {v | ∀ a : Fin 2, o a ≤ v a ∧ v a < o a + (L : ℤ) ^ j}

/-- The two coefficient norm claims with MemLp in every component (L4588–L4593).
The common mixed norms use half weight on ordered pairs. -/
def PinBoundsAt {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain) (B : ℕ → ℝ)
    (k : Fin (J + 1)) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (p M Cp Ce : ℝ) (j : ℕ) : Prop :=
  let μ := R.law X J
  let r := fun i : ℕ => (L : ℝ) ^ j / (L : ℝ) ^ i
  ∀ (i : Fin J), i.val < k.val →
    (∀ a b, MemLp (fun q => R.tensor X k A i q a b) (ENNReal.ofReal p) μ) ∧
    (∀ a, MemLp (fun q => R.error X k A i q a) (ENNReal.ofReal p) μ) ∧
    FormCalc.pairNorm μ p (fun a b q => R.tensor X k A i q a b) ≤
      Cp * r i * (1 + Real.log (B i)) ^ 30 / B i * (B i / B k) ^ Cp ∧
    Bg.MixedNorm.squareNorm μ p (fun x q => liftAtSite (R.error X k A i q) x) ≤
      Ce * r i * B i ^ (-M)

/-- Common family of explicit formulae and regular histories, with the same
support-square scale j as the witness of the margin. The local action is tested
at the specified accuracy and moment, before taking coefficient norms. -/
def PinOnHistories (n L : ℕ) [NeZero L]
    (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (C_L : ℝ) (d : ℕ → ℕ) (c C P Dlog H M₀ : ℝ)
    (Jorder J' : ℕ) (Cjet : ℕ → ℝ) (actionOrder : ℝ) (qScore : ℝ≥0) (Cscore Pper B₀ : ℝ)
    (transport : ℝ)
    (result : ∀ (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
      PinRun n L → (ℕ → ℝ) → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (J m₀ j : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
    (∀ i, IsForm F (κ i)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
    LocMarginAt L s.N m₀ j (t 0) (w 0) (B m₀) Pper → B₀ ≤ B m₀ →
    ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ A F σpoly C_L d c C Jorder m₀ Cjet b κ Cfree →
      (∀ i < m₀, SpinScoreLe K (rectChain t w) β b i (D i).localAction qScore
        (Cscore * (b i) ^ (-actionOrder))) →
      result t w ⟨K.grid, b, β, D, J', transport⟩ B J m₀ j

/-- The principal conclusions for one history. C_i and e_i are the explicit
arrays in the recursion. They give the existential statement of L4581. -/
def PinResult (identify bound : Bool) {n L J : ℕ} [NeZero L] {t w : ℕ → ℕ}
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] (R : PinRun n L) (B : ℕ → ℝ)
    (m₀ j : ℕ) (p M Cr Cp Ce : ℝ) : Prop :=
  let X := rectChain t w
  ∀ (k : Fin (J + 1)), k.val ≤ m₀ →
    ∀ S A, PinStart X k S A →
      (identify = true →
        (∀ (i : Fin J), i.val < k.val →
          X.IsLocFuture i.val (R.tensor X k A i) ∧ X.IsLocFuture i.val (R.error X k A i) ∧
          ∀ q, PinAlternating (R.tensor X k A i q)) ∧
        PinRangeAt R X B k A S Cr ∧ PinConditionalIdentity R k A) ∧
      (bound = true → PinInSquare X R k j S → PinBoundsAt R X B k A p M Cp Ce j)

/-- Orders and thresholds for the joint primitive (L4577–L4580, L4683).
Every transport multiplier above the structural minimum is allowed. The exponent for order 2p
precedes M. The accuracy determines minima for the three orders and the score moment. Each
order and moment can be increased before the history and the common recentered error are used. -/
def PinQuantified (test : (n L J : ℕ) → [NeZero L] →
    (t w : ℕ → ℕ) → [∀ i, NeZero (t i)] → [∀ i, NeZero (w i)] →
    PinRun n L → (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σpoly →
      (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c → c ≤ C →
    ∃ Cr transportMin : ℝ, 0 < Cr ∧ 0 < transportMin ∧ ∀ transport ≥ transportMin,
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ p : ℝ, 2 ≤ p → ∃ Cp C₂p : ℝ, 0 < Cp ∧ 0 < C₂p ∧
    ∀ M : ℝ, 0 < M → ∃ a actionMin : ℝ, ∃ liftMin pinMin : ℕ, ∃ qMin : ℝ≥0,
    M + C₂p + 3 < a ∧ a + 2 ≤ actionMin ∧ 2 * p ≤ (qMin : ℝ) ∧
    ∀ qScore ≥ qMin, ∀ actionOrder ≥ actionMin, ∀ Jorder ≥ liftMin, ∀ J' ≥ pinMin,
    ∀ (Cjet : ℕ → ℝ) (Cscore : ℝ), 0 < Cscore →
    ∃ Ce P₀ : ℝ, 0 < Ce ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧
      PinOnHistories n L K φ A F σpoly C_L d c C P Dlog H M₀
        Jorder J' Cjet actionOrder qScore Cscore Pper B₀ transport
        (fun t w => fun [_] [_] R B J m₀ j => @test n L J _ t w _ _ R B m₀ j p M Cr Cp Ce)

/-- e.pin.mixed, L4643–L4652. The mixed gradient of the transported tensor, the new tensor and the
transported tensor itself against the maximal norm of the later rotations. Inputs: the majorants of
`PinLocalBounds`, the gradient contraction of the lift in either index, `PinMixedRecurrence`, the row
bounds of the product and the reciprocal sum. Used by `PinComparison` and `PinGrowth`. -/
def PinMixedMoments.Stmt : Prop :=
  PinQuantified fun _ _ J => fun [_] t w [_] [_] R B m₀ _ p _ _ Cp _ =>
    let X := rectChain t w
    let μ := R.law X J
    ∀ (k : Fin (J + 1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
      ∀ (i : Fin J), i.val < k.val →
        let H := max 1 ((Finset.Icc (i.val + 1) k.val).sup fun l =>
          pinSup μ p (fun x q => liftAtSite (R.atLevel X k A l q).1 x))
        (∀ x y, MemLp (fun q => pinBlock (R.atLevel X k A i q).2 x y) (ENNReal.ofReal p) μ) ∧
        ENNReal.ofReal (R.strength i) *
          (pinSup μ p (fun (e : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) q =>
              pinMixedGrad (X.per i) (R.atLevel X k A i q).2 e.1 e.2) +
            pinSup μ p (fun (z : X.Grp i × X.Grp i) q => pinBlock (R.tensor X k A i q) z.1 z.2)) ≤
          ENNReal.ofReal Cp * H ∧
        pinSup μ p (fun (z : X.Grp i × X.Grp i) q => pinBlock (R.atLevel X k A i q).2 z.1 z.2) ≤
          ENNReal.ofReal (Cp * (1 + Real.log (B i / B k))) * H

/-- e.pin.square, L4643–L4659, first pass with the chord weight bounded by log b.
`PinVerticalBounds`, `PinMixedMoments` and prediction row bounds give the inputs
to `PinSquareStep`. Smoothness on the finite history gives the coefficient moments. -/
def PinComparison.Stmt : Prop :=
  PinQuantified fun _ _ J => fun [_] t w [_] [_] R _ m₀ _ p _ _ Cp _ =>
    let X := rectChain t w
    1 < Cp ∧ ∀ (k : Fin (J + 1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
      (∀ (i : Fin (J + 1)), i.val ≤ k.val → ∀ x,
        MemLp (fun q => liftAtSite (R.atLevel X k A i q).1 x) (ENNReal.ofReal p) (R.law X J)) ∧
      PinSquareStepAt R X (fun i => (R.lift i).covariance) k A p Cp (1 - Cp⁻¹)
        (fun i => spinNoise (R.strength i) * Real.log (R.strength i))

/-- e.pin.square, L4661–L4666. PinComparison, the prediction row sums,
DriftLogWeightedSums and PinBackwardGrowth give the preliminary moment bound,
used at twice the moment in the lag argument. -/
def PinPreliminaryGrowth.Stmt : Prop :=
  PinQuantified fun _ _ J => fun [_] t w [_] [_] R B m₀ _ p _ _ Cp _ =>
    let X := rectChain t w
    ∀ (k : Fin (J + 1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
      ∀ i : Fin (J + 1), i.val ≤ k.val →
        pinSup (R.law X J) p (fun x q => liftAtSite (R.atLevel X k A i q).1 x) ≤
          ENNReal.ofReal (Cp * Real.exp (Cp * (1 + Real.log (B i)) ^ 3))

/-- The frame of `PinQuantified` with one more structural number, the rate of a chord weight.
The rate comes from `PinVerticalBounds` or `LiftOneEdge`, which choose it after L, so it follows
L and the constants of the lift and precedes the moment. -/
def PinQuantifiedRate (test : ℝ → (n L J : ℕ) → [NeZero L] →
    (t w : ℕ → ℕ) → [∀ i, NeZero (t i)] → [∀ i, NeZero (w i)] →
    PinRun n L → (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σpoly →
      (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c → c ≤ C →
    ∀ rate : ℝ, 0 < rate →
    ∃ Cr transportMin : ℝ, 0 < Cr ∧ 0 < transportMin ∧ ∀ transport ≥ transportMin,
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ p : ℝ, 2 ≤ p → ∃ Cp C₂p : ℝ, 0 < Cp ∧ 0 < C₂p ∧
    ∀ M : ℝ, 0 < M → ∃ a actionMin : ℝ, ∃ liftMin pinMin : ℕ, ∃ qMin : ℝ≥0,
    M + C₂p + 3 < a ∧ a + 2 ≤ actionMin ∧ 2 * p ≤ (qMin : ℝ) ∧
    ∀ qScore ≥ qMin, ∀ actionOrder ≥ actionMin, ∀ Jorder ≥ liftMin, ∀ J' ≥ pinMin,
    ∀ (Cjet : ℕ → ℝ) (Cscore : ℝ), 0 < Cscore →
    ∃ Ce P₀ : ℝ, 0 < Ce ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧
      PinOnHistories n L K φ A F σpoly C_L d c C P Dlog H M₀
        Jorder J' Cjet actionOrder qScore Cscore Pper B₀ transport
        (fun t w => fun [_] [_] R B J m₀ j => @test rate n L J _ t w _ _ R B m₀ j p M Cr Cp Ce)

/-- u.s1011.pin-growth, L4668–L4677. Lag the outgoing field on the same run.
`PinComparison` at p, `PinPreliminaryGrowth` at 2p, the free product rows, and `LiftChordLag`
control the fields times truncated chord weights. The rate is that of the pointwise transport
estimates (`PinVerticalBounds`), which depends on L. The threshold for L does not see it. -/
def PinLagMoments.Stmt : Prop :=
  PinQuantifiedRate fun rate _ _ J => fun [_] t w [_] [_] R _ m₀ _ p _ _ Cp _ =>
    let X := rectChain t w
    let μ := R.law X J
    ∀ (k : Fin (J + 1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
      let H := fun i => max 1 ((Finset.Icc i k.val).sup fun l =>
        pinSup μ p (fun x q => liftAtSite (R.atLevel X k A l q).1 x))
      ∀ (i : Fin J), i.val < k.val → ∀ (x : X.Grp i) (Y : X.Grp (i.val + 1)),
        ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          let f := fun q : X.LocHistory J _ =>
            let D := R.lift i
            let Z := min (Real.log D.strength)
              (X.liftChordWeight D.grid D.strength D.nextStrength rate i x
                (q i.castSucc) (q i.succ))
            Z ^ r • liftAtSite (R.atLevel X k A (i.val + 1) q).1 Y
          MemLp f (ENNReal.ofReal p) μ ∧
            eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal Cp * H (i.val + 1)

/-- u.s1011.pin-growth, L4668–L4683. View the preliminary estimate at 4p
and the separated estimates at p and 2p on the same choice of arrays.
`PinMixedMoments` and `PinLagMoments` supply the bounds used in the second square comparison. -/
def PinGrowth.Stmt : Prop :=
  PinQuantified fun _ _ J => fun [_] t w [_] [_] R B m₀ _ p _ _ Cp _ =>
    let X := rectChain t w
    ∀ (k : Fin (J + 1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
      PinGrowthAt R X B k A p Cp

/-- t.pin.primitive/identity, L4685–L4693. The algebraic telescope before
conditioning. A vertical rotation at its own level has zero tangent action.
Inputs: `PinHistoryWedge`, `PinTransport` and `LiftProducts`. -/
def PinHistoryPrimitive.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (S : Set (X.Grp k)),
    PinStart X k S A → 3 ≤ n → X.IsCompatible R.grid J →
    (∃ K : ℕ → ℝ, ∀ i < J, (R.grid i).IsRegular K ∧ 0 < R.strength i) →
    (∀ (i : Fin (J + 1)), PinSmooth (X.locAction (n := n) R.grid R.strength R.beta i)) →
    (∀ (i : Fin J), i.val < k.val → ∀ a b, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep R.lift (X.pinHistory q) i a b)) →
    (∀ (i : Fin J), i.val < k.val → X.IsLocFuture i.val (R.tensor X k A i) ∧
      (∀ q, PinAlternating (R.tensor X k A i q)) ∧
      ∀ a b, PinSmooth (fun q => R.tensor X k A i (X.pinHistory q) a b)) →
    ∀ q,
      let C := fun r => ∑ i : Fin J, if i.val < k.val then
        liftTensor (X.pinFieldMatrix R.lift i (X.pinHistory r))
          (R.tensor X k A i (X.pinHistory r)) else 0
      let F := fun i : Fin J => R.stepError X k A i q -
        pinInsert (X.pinTotalScore R.lift R.grid R.strength R.beta i q) (R.tensor X k A i q)
      pinOne (X.pinField R.lift k (A q) q) (X.pinConfig q) =
        pinOne (pinDiv (X.pinHistoryAction R.grid R.strength R.beta) C (X.pinConfig q) +
          ∑ i : Fin J, if i.val < k.val then X.pinField R.lift i (F i) q else 0) (X.pinConfig q)

/-- Smooth compact data and the error moments for conditional disintegration. -/
def PinFibreReady {n L J : ℕ} [NeZero L] {t w : ℕ → ℕ}
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] (R : PinRun n L) (k : Fin (J + 1))
    (A : (rectChain t w).LocHistory J n → LiftLabel ((rectChain t w).Grp k) n → ℝ) : Prop :=
    let X := rectChain t w
    let μ := R.law X J
    3 ≤ n ∧ 3 ≤ t 0 ∧ 3 ≤ w 0 ∧
    X.IsCompatible R.grid J ∧
    (∃ K : ℕ → ℝ, ∀ j < J, (R.grid j).IsRegular K ∧ 0 < R.strength j) ∧
    (∀ (i : Fin (J + 1)), PinSmooth (X.locAction (n := n) R.grid R.strength R.beta i)) ∧
    (∀ (i : Fin J), i.val < k.val → ∀ a b, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep R.lift (X.pinHistory q) i a b)) ∧
    (∀ (i : Fin J), i.val < k.val → X.IsLocFuture i.val (R.tensor X k A i) ∧
      (∀ q, PinAlternating (R.tensor X k A i q)) ∧
      (∀ a b, PinSmooth (fun q => R.tensor X k A i (X.pinHistory q) a b)) ∧
      ∀ a, MemLp (fun q => R.error X k A i q a) 2 μ)

/-- t.pin.primitive/identity, L4694–L4697 and L4710. LiftHistory gives the
conditional hats. The tangent-field identity `PinHistoryPrimitive` is paired with a
microscopic one-form and a smooth exterior multiplier. Fubini and the countable
smooth core of FormCalc give the fibre graph. -/
def PinPrimitiveIdentity.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (t w : ℕ → ℕ)
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] (R : PinRun n L) (k : Fin (J + 1))
    (A : (rectChain t w).LocHistory J n → LiftLabel ((rectChain t w).Grp k) n → ℝ) S,
    PinStart (rectChain t w) k S A → PinFibreReady R k A →
    PinConditionalIdentity R k A

/-- Site counts and coefficientwise moments for the final mixed norms. -/
def PinCountReady {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain) (B : ℕ → ℝ)
    (k : Fin (J + 1)) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (p M Cp Ce E : ℝ) (j : ℕ) : Prop :=
    let μ := R.law X J
    ∀ (i : Fin J), i.val < k.val →
      B k ≤ B i ∧ 1 < B k ∧
      (∀ a b, MemLp (fun q => R.tensor X k A i q a b) (ENNReal.ofReal p) μ) ∧
      (∀ a, MemLp (fun q => R.error X k A i q a) (ENNReal.ofReal p) μ) ∧
      ∃ (F : Finset (X.Grp i)) (G : X.Grp i → Finset (X.Grp i)) (u v : ℝ),
        let r := (L : ℝ) ^ j / (L : ℝ) ^ i.val
        let σ := 1 + Real.log (B i)
        0 ≤ u ∧ 0 ≤ v ∧
        Real.sqrt ((F.card : ℝ) * (Finset.univ.sup fun x => (G x).card) : ℝ) *
            (Fintype.card (Bg.RotPlane n) : ℝ) / Real.sqrt 2 * u ≤ Cp * r * σ ^ 30 ∧
        Real.sqrt F.card * v ≤ Ce * r ∧
        (∀ x y, x ∉ F ∨ y ∉ G x →
          ∀ q a b, R.tensor X k A i q (x, a) (y, b) = 0) ∧
        (∀ x, x ∉ F → ∀ q a, R.error X k A i q (x, a) = 0) ∧
        (∀ x y, eLpNorm (fun q => pinBlock (R.tensor X k A i q) x y)
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (u / B i * (B i / B k) ^ E)) ∧
        ∀ x, eLpNorm (fun q => liftAtSite (R.error X k A i q) x)
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (v * B i ^ (-M))

/-- t.pin.primitive/bounds, L4699–L4707. Convert site and partner counts plus
the coefficientwise bounds into the two mixed norms. The growth exponent is E.
The site and partner factors refer to actual quotient sites. -/
def PinPrimitiveBounds.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain) (B : ℕ → ℝ)
    (k : Fin (J + 1)) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (p M Cp Ce E : ℝ) (j : ℕ), 2 ≤ p → 0 < Cp → 0 < Ce → 0 ≤ E → E ≤ Cp →
    PinCountReady R X B k A p M Cp Ce E j →
    PinBoundsAt R X B k A p M Cp Ce j

/-- t.pin.primitive, order selection and coefficient inputs (L4578, L4683,
L4699–L4707). Inputs: LiftProductError and PinLocalResidual at the joint orders,
PinGrowth at p and 2p, and LiftCopySupport. The score and chord moments use the
same history and local action. This statement leaves the fibre identity and
the mixed counting estimates to PinPrimitiveIdentity and PinPrimitiveBounds. -/
def PinPrimitiveInputs.Stmt : Prop :=
  PinQuantified fun _ _ J => fun [_] t w [_] [_] R B m₀ j p M Cr Cp Ce =>
    let X := rectChain t w
    ∀ (k : Fin (J + 1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
      (∀ (i : Fin J), i.val < k.val → X.IsLocFuture i.val (R.error X k A i)) ∧
      PinRangeAt R X B k A S Cr ∧ PinFibreReady R k A ∧
      (PinInSquare X R k j S → PinCountReady R X B k A p M Cp Ce Cp j)

/-- t.pin.primitive, L4577–L4596. The main application fixes one common order for
all supported A and all levels; the growth exponent is chosen before M. -/
def PinPrimitive.Stmt : Prop :=
  PinQuantified fun n L J => fun [_] t w [_] [_] R B m₀ j p M Cr Cp Ce =>
    @PinResult true true n L J _ t w _ _ R B m₀ j p M Cr Cp Ce

end SigmaModel


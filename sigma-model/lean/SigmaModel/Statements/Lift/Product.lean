module

public import SigmaModel.Statements.Lift.Chords
public import SigmaModel.Statements.Lift.Copy
public import SigmaModel.Statements.Lift.Moments
public import SigmaModel.Statements.Lift.Square
public import SigmaModel.Statements.Drift.Product

/-!
# Products of the explicit lifts

p.lift.product/gradient and p.lift.product/error, L4240–L4289.
The hypotheses refer to the common available prefix and exactly one family of local
formulas. The corrected statement fixes the chosen orders before the period and the strength threshold.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal
namespace SigmaModel

/-- The offered family is the formula of the one observation at each actual level. -/
def LiftProductFamily {n L : ℕ} [NeZero L] (D : ℕ → LiftStepData n L) (K : StepRules)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (C_L : ℝ) (d : ℕ → ℕ) (c C : ℝ) (Jorder m₀ : ℕ) (Cjet : ℕ → ℝ)
    (b : ℕ → ℝ) (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ) : Prop :=
  ∀ i < m₀, (D i).Matches K b κ Cfree i ∧ (D i).order = Jorder ∧ (D i).upper = C ∧
    (D i).IsLocal φ A F σpoly C_L d Cjet ∧
    ∀ V, Bg.MatrixInSpectralInterval c C ((D i).chart.precision V)

/-- p.lift.one/construct and p.lift.product, L3989–L3995, L4003–L4020,
L4240–L4247. Inputs: `SpinActionSmoothing`, `LocPrefixExtension`,
and `LiftChart`. The one remainder is usable at every moment and inverse order.
`SpinScoreLe` supplies strong measurability and the finite score bound. -/
def LiftFamilyExists.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < C_L →
      LocRegularRules K φ L A C_L σpoly →
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∃ d : ℕ → ℕ, ∀ M : ℝ, 0 < M →
    ∃ (Cjet : ℕ → ℝ) (Cscore : ℝ≥0 → ℝ) (P₀ : ℝ), (∀ p ≥ 1, 0 < Cscore p) ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (m₀ : ℕ),
      (∀ k, IsForm F (κ k)) → IsFreeTower K.grid κ Cfree →
      SpinActionInput K s F κ σpoly C_L β b Y →
      LocChordScales s L P Dlog H M₀ β b B → m₀ ≤ s.N → B₀ ≤ B m₀ →
      ∃ R : ∀ i, (spinActionPatch (1 + Real.log (b i)) 0 → Amb n) → ℝ,
        ∀ Jorder : ℕ,
        let D : ℕ → LiftStepData n L :=
          fun i => ⟨K, i, b i, b (i + 1), κ i, Cfree i, R i, C, Jorder⟩
        LiftProductFamily D K φ A F σpoly C_L d c C Jorder m₀ Cjet b κ Cfree ∧
        ∀ (J : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
          LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
          ∀ p ≥ 1, ∀ i < m₀, SpinScoreLe K (rectChain t w) β b i (D i).localAction p
            (Cscore p * (b i) ^ (-M))

/-- G_p(i) from L4252, as a square counting norm of labelwise Lp norms.
The history product has a depth argument; the equality identifies its top level with k. -/
noncomputable def liftProductGradNorm {n L J : ℕ} [NeZero L]
    (X : TorusChain) (μ : Measure (X.LocHistory J n)) (p : ℝ)
    (D : ℕ → LiftStepData n L) (i k : ℕ) (a : LiftLabel (X.Grp k) n → ℝ) : ℝ :=
  if hi : i ≤ k then
    let A := fun q => X.liftHistoryProduct D i (k - i) q *ᵥ
      cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) (show k = i + (k - i) by omega)) a
    let dA := liftSpatialGrad (X.per i).step (fun x q => liftAtSite (A q) x)
    Bg.MixedNorm.squareNorm μ p dA
  else 0

/-- Propositions used along the gradient argument. -/
inductive LiftProductStage where
  | preliminary
  | lagRecurrence
  | gradient

/-- Common quantifiers for the gradient argument. The constant of the estimate precedes
the orders and the input from the smoothing procedure. The lag argument uses an even
moment. The final claim holds at any real moment by monotonicity. -/
noncomputable def LiftProductGrowth (stage : LiftProductStage) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σpoly → (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) →
      0 < c → c ≤ C →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → ∀ p : ℝ, 2 ≤ p →
      (stage = .lagRecurrence → ∃ q : ℕ, Even q ∧ p = q) →
    ∃ Cgrowth : ℝ, 0 < Cgrowth ∧
    ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ),
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ A F σpoly C_L d c C Jorder m₀ Cjet b κ Cfree →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      ∀ k ≤ m₀, ∀ (a : LiftLabel (X.Grp k) n → ℝ),
        let da := liftSpatialGrad (X.per k).step (fun x (_ : Unit) => liftAtSite a x)
        let initial := Real.sqrt (∑ e, ‖da e ()‖ ^ 2)
        let G := fun i => liftProductGradNorm X μ p D i k a
        let Gpeak := fun i => ((Finset.Icc i k).sup (fun j => (G j).toNNReal) : ℝ≥0)
        let Gplus := fun i => (Gpeak i : ℝ)
        (∀ (i : ℕ) (_hi : i ≤ k), ∀ e, MemLp (fun q =>
          let h := fun j => (X.liftHistoryProduct D i (k - i) q *ᵥ
            cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) (show k = i + (k - i) by omega))
              a) j
          liftSpatialGrad (X.per i).step (fun x (_ : Unit) => liftAtSite h x) e ())
          (ENNReal.ofReal p) μ) ∧
        ∀ i ≤ k, match stage with
        | .preliminary => G i ≤ Cgrowth * Real.exp (Cgrowth * (1 + Real.log (B i)) ^ 3) * initial
        | .lagRecurrence => Gplus i ^ 2 ≤ Cgrowth * initial ^ 2 +
            Cgrowth * ∑ j ∈ Finset.Ico i k, (b j)⁻¹ * Gplus (j + 1) ^ 2
        | .gradient => G i ≤ Cgrowth * (B i / B k) ^ Cgrowth * initial

/-- p.lift.product/gradient, preliminary estimate (L4252–L4264).
Inputs: `LiftOneEdge`, `LiftSquarePred`, `LiftSquareSum`, `DriftLogWeightedSums`.
This is needed at twice the target moment to control the remote-chord error. -/
def LiftProductPreliminary.Stmt : Prop := LiftProductGrowth .preliminary

/-- p.lift.product/gradient, lag and recurrence (L4266–L4288).
Input: `LiftProductPreliminary`, `LiftChordLag` and `LiftSquareSum`.
The weight of the free term has lag at both levels. -/
def LiftProductLag.Stmt : Prop := LiftProductGrowth .lagRecurrence

/-- p.lift.product/gradient, L4241–L4243 and L4287–L4289.
Inputs: `LiftProductLag`, backwards Gronwall and `DriftReciprocalSums`.
Measurability and moments come from the finite smooth products. -/
def LiftProductGradient.Stmt : Prop := LiftProductGrowth .gradient

/-- p.lift.product/error, L4244–L4246 and L4289. Inputs: `LiftProductGradient`,
`LiftCopyMatrices`, `LiftOffsetBound` and `LiftMoments`. The action accuracy
and Gaussian inverse order are chosen together. The horizon can be longer
than k; the array depends only on levels i+1 through k. -/
def LiftProductError.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σpoly → (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) →
      0 < c → c ≤ C →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → ∀ p a : ℝ, 2 ≤ p → 0 < a →
    ∃ (M : ℝ) (J₀ : ℕ) (q : ℝ≥0), 0 < M ∧ 1 ≤ q ∧
    ∀ Jorder ≥ J₀, ∀ (Cjet : ℕ → ℝ) (Cscore : ℝ), 0 < Cscore →
    ∃ Kerror P₀ : ℝ, 0 < Kerror ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      ∀ D : ℕ → LiftStepData n L,
        LiftProductFamily D K φ A F σpoly C_L d c C Jorder m₀ Cjet b κ Cfree →
        let X := rectChain t w
        let μ := X.locHistoryLaw (n := n) K.grid b β J
        (∀ j < m₀, SpinScoreLe K X β b j (D j).localAction q (Cscore * (b j) ^ (-M))) →
        ∀ (i : Fin J) (k : ℕ) (_hik : i.val < k), k ≤ m₀ →
        ∀ α : LiftLabel (X.Grp k) n,
          let v := fun z => X.liftHistoryProduct D (i.val + 1) (k - (i.val + 1)) z *ᵥ
            cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
              (show k = i.val + 1 + (k - (i.val + 1)) by omega)) (Pi.single α 1)
          let f := X.liftHistoryError D K.grid b β i v
          MemLp f (ENNReal.ofReal p) μ ∧
            eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Kerror * (B i) ^ (-a))

/-- p.lift.product, L4240–L4247. Both conclusions apply to one and the same family.
`Assembly` combines the lower bounds on L, the margin and strength without changing
the family supplied to either estimate. The gradient constant is chosen before a. -/
def LiftProductTogether.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σpoly → (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) →
      0 < c → c ≤ C →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → ∀ p : ℝ, 2 ≤ p →
    ∃ Cgrowth : ℝ, 0 < Cgrowth ∧ ∀ a : ℝ, 0 < a →
    ∃ (M : ℝ) (J₀ : ℕ) (q : ℝ≥0), 0 < M ∧ 1 ≤ q ∧
    ∀ Jorder ≥ J₀, ∀ (Cjet : ℕ → ℝ) (Cscore : ℝ), 0 < Cscore →
    ∃ Kerror P₀ : ℝ, 0 < Kerror ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      ∀ D : ℕ → LiftStepData n L,
        LiftProductFamily D K φ A F σpoly C_L d c C Jorder m₀ Cjet b κ Cfree →
        let X := rectChain t w
        let μ := X.locHistoryLaw (n := n) K.grid b β J
      (∀ k ≤ m₀, ∀ (a : LiftLabel (X.Grp k) n → ℝ),
        let da := liftSpatialGrad (X.per k).step (fun x (_ : Unit) => liftAtSite a x)
        let initial := Real.sqrt (∑ e, ‖da e ()‖ ^ 2)
        let G := fun i => liftProductGradNorm X μ p D i k a
        (∀ (i : ℕ) (_hi : i ≤ k), ∀ e, MemLp (fun q =>
          let h := fun j => (X.liftHistoryProduct D i (k - i) q *ᵥ
            cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) (show k = i + (k - i) by omega))
              a) j
          liftSpatialGrad (X.per i).step (fun x (_ : Unit) => liftAtSite h x) e ())
          (ENNReal.ofReal p) μ) ∧
        ∀ i ≤ k, G i ≤ Cgrowth * (B i / B k) ^ Cgrowth * initial) ∧
      ((∀ j < m₀, SpinScoreLe K X β b j (D j).localAction q (Cscore * (b j) ^ (-M))) →
        ∀ (i : Fin J) (k : ℕ) (_hik : i.val < k), k ≤ m₀ →
        ∀ α : LiftLabel (X.Grp k) n,
          let v := fun z => X.liftHistoryProduct D (i.val + 1) (k - (i.val + 1)) z *ᵥ
            cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
              (show k = i.val + 1 + (k - (i.val + 1)) by omega)) (Pi.single α 1)
          let f := X.liftHistoryError D K.grid b β i v
          MemLp f (ENNReal.ofReal p) μ ∧
            eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Kerror * (B i) ^ (-a))
)

end SigmaModel


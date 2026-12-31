module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Statements.Grad.Velocity
public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Hist.Omissions

/-!
# u.grad.historyScore, u.grad.historyCoupling, u.grad.duality,
# u.grad.omissions, t.grad.project/gradient, t.grad.project/variance
P2:L3529–3602. These statements use the actual history weights, undo maps,
and residual law. A coupled velocity is required only at a fixed V,w.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff SigmaModel.Hist
open scoped ContDiff NNReal ENNReal

namespace SigmaModel

noncomputable section

def gradUndoVelocity {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (r : State X Y n) (Γ : h.Collection)
    (u : X ⊕ Y → Amb n) : X → Amb n :=
  fderiv ℝ (normalizedExtension (fun q =>
    Bg.ambientConfig (Collection.undo Γ (splitState q)).1)) (Bg.ambientConfig (joinState r)) u

def gradBlockSq {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (G : State X Y n → ℂ)
    (r : State X Y n) (o : Site R R) : ℝ :=
  ∑ z : X ⊕ Y, if h.blockOf z = o then complexSiteSq (G ∘ splitState) (joinState r) z else 0

/-- The common history derivative and local error estimate, including the
initial singleton-block step (Y = Empty). P2:L3531–3551,L3659–3663. -/
def GradHistoryBlock.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ C α c₀ cPath u₀ : ℝ, 1 ≤ C → 0 < α →
    0 < c₀ → 0 < cPath → 0 < u₀ → u₀ ≤ α/16 →
    ∀ P sStar : ℕ, ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ h : StepData X Y (Site R R) J n, b₀ ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P →
      Hist.Incoming h C P α sStar →
    ∀ (f : Config X n → ℂ), Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (Prod.fst '' h.chart)) →
    ∀ r ∈ h.chart,
      let G := historyMean h f
      let F := historyTest h f r
      MemLp F 2 (h.π ∅ r) ∧
      ContDiffOn ℝ ∞ (normalizedExtension (G ∘ splitState))
        (ambientChart (splitState ⁻¹' h.chart)) ∧
      (∀ u : X ⊕ Y → Amb n, Tangent (joinState r) u →
        ∀ o : Site R R,
          Integrable (fun Γ => ∑ x : X, if h.block x = o then
            ‖gradUndoVelocity h r Γ u x-u (.inl x)‖^2 else 0) (h.π ∅ r) ∧
          (∫ Γ, ∑ x : X, if h.block x = o then
            ‖gradUndoVelocity h r Γ u x-u (.inl x)‖^2 else 0 ∂h.π ∅ r) ≤
              B*Real.exp (-c*h.b)*∑ z : X ⊕ Y, if h.blockOf z = o then ‖u z‖^2 else 0) ∧
      (∀ u : X ⊕ Y → Amb n, Tangent (joinState r) u →
        let S := histCov (h.π ∅ r)
          (fun Γ => (∑ z, h.score ∅ r z (u z) Γ : ℝ)) F
        fderiv ℝ (normalizedExtension (G ∘ splitState)) (Bg.ambientConfig (joinState r)) u =
          (∫ Γ, fderiv ℝ (normalizedExtension f) (Bg.ambientConfig (Collection.undo Γ r).1)
            (gradUndoVelocity h r Γ u) ∂h.π ∅ r) + S ∧
        ∀ o, (∀ z, h.blockOf z ≠ o → u z = 0) →
          ‖S‖^2 ≤ B*Real.exp (-c*h.b)*countSq u*historyRemoval h u₀ (some o) f r) ∧
      ∀ o, gradBlockSq h G r o ≤
        B*(∫ Γ, ∑ x, if h.block x = o then complexSiteSq f (Collection.undo Γ r).1 x
          else 0 ∂h.π ∅ r) + B*Real.exp (-c*h.b)*historyRemoval h u₀ (some o) f r

/-- Exact input identifications for the observation step; these are the
hypotheses of HistoryObservationKernel and HistoryRegularIntegral. -/
def GradObservationInput {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
    (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (θ : ℝ) (alloc : Allocation g) (C α c₀ cPath : ℝ) (P sStar : ℕ) : Prop :=
  g.Legal ∧ IsBump D.φ ∧ 1/2 ≤ θ ∧ θ ≤ 2 ∧ D.b = h.b ∧ D.Z = h.Z ∅ ∧
  CutoffGuards (R := g.fine) (n := d+1) D.tests ∧
  CutoffGuards (R := g.coarse) (n := d+1) D.tests ∧
  RuleProperties h C P c₀ cPath ∧ RuleSmooth h C P ∧ Hist.Incoming h C P α sStar ∧
  alloc.Bounds ∧ ObservationStep g h D.φ D.tests D.incoming.U D.centres θ alloc ∧
  ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (D.centres V x : Amb (d+1))))
    (ambientChart (chart (2*D.tests.τ)))

/-- Outputs of the compact lift and the regular metric inequality, at the
actual V,w. The regular velocity and compact velocity use the same response. -/
def GradObservationLift {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ) (Kvel a B c A : ℝ) : Prop :=
  ∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
    ∀ w : g.Y → Amb (d+1), Tangent V w →
    ∃ E : Frame d g.X, Stiff.IsFrame (D.pred V) E ∧
    ∃ u, Measurable u ∧ IsResponse D V E w u ∧
    ∃ ν, GradCompactCoupling D V E w u a B c ν ∧
      Integrable (fun z => normalizedExtension (fun q =>
        metric Kvel W q (liftVelocity D V E w u z)) (D.q V E z))
        (euclidLaw D.b (D.W V E)) ∧
      (∫ z, normalizedExtension (fun q => metric Kvel W q (liftVelocity D V E w u z))
        (D.q V E z) ∂euclidLaw D.b (D.W V E)) ≤ A*metric Kvel W' V w

/-- P2:L3499–3503,L3553. The differentiated version on the enlarged chart,
including zeros of the output cutoff. Compact margins give integrability
under the omitted measures at fixed volume. The projected test is read on the chart only: outside
it the centres are arbitrary, so measurability is asserted for the test cut to the chart. -/
def GradProjectedRegularity.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (g : Grid) [LinearOrder g.TestLabel]
    (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (θ : ℝ) (alloc : Allocation g) (C α c₀ cPath : ℝ) (P sStar : ℕ),
    GradObservationInput D h θ alloc C α c₀ cPath P sStar →
    ∀ (f : Config g.X (d+1) → ℂ), Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
    let F := projectedTest D h f
    Measurable ((chart D.tests.τ).indicator F) ∧ ContDiffOn ℝ ∞ (normalizedExtension F)
      (ambientChart (chart D.tests.τ)) ∧
    ∀ Kvel W', (∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
      ∀ w, Tangent V w → countSq w / 2 ≤ metric Kvel W' V w) →
      costIntegrable D.tests (D.b*θ) Kvel (D.output θ) W' F ∧
      ∀ u₀ : ℝ, 0 < u₀ → u₀ ≤ α/16 →
        removalIntegrable D.tests (D.b*θ) (D.output θ) (fun o => residualRemoval D h u₀ o f)

/-- P2:L3553–3569. Compare before pairing with the possibly large
gradient. The history is drawn conditionally on the compact spin alone. -/
def GradHistoryCoupling.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ C α c₀ cPath a B c aW BW Kvel : ℝ, 1 ≤ C → 0 < α → 0 < c₀ →
      0 < cPath → 0 < a → 0 < B → 0 < c → 0 < aW → 0 < BW → 1 ≤ Kvel →
    ∀ P sStar : ℕ, ∃ B' c' b₀ : ℝ, 0 < B' ∧ 0 < c' ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel]
      (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
      (θ : ℝ) (alloc : Allocation g), g.L = L → b₀ ≤ D.b →
      GradObservationInput D h θ alloc C α c₀ cPath P sStar →
    ∀ W : Matrix g.X g.X ℝ, (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
    ∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
    ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ u, Measurable u → IsResponse D V E w u →
    ∀ ν, GradCompactCoupling D V E w u a B c ν →
      let joint := ν.bind (fun z =>
        (h.π ∅ (z.2.1,V)).map (fun Γ => (z,Γ)))
      let X := fun z : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
        (Collection.undo z.2 (z.1.2.1,V)).1
      let Y := fun z : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
        gradUndoVelocity h (z.1.2.1,V) z.2 (Sum.elim z.1.2.2 w)
      let v := fun z : (EuclidCoords g.X d × SpinVelocity g d) × h.Collection =>
        liftVelocity D V E w u z.1.1
      IsProbabilityMeasure joint ∧ Measurable X ∧ AEMeasurable Y joint ∧
      (∀ᵐ z ∂joint, Tangent (X z) (Y z)) ∧
      (∀ x, MemLp (fun z => Y z x-v z x) 2 joint ∧
        euclidLp joint 2 (fun z => Y z x-v z x) ≤ B'*Real.exp (-c'*D.b)*D.H a w x ∧
        euclidLp joint 2 (fun z => (X z x : Amb (d+1))-D.q V E z.1.1 x) ≤
          B'*Real.exp (-c'*D.b)) ∧
      Integrable (fun z => metric Kvel W (X z) (Y z)) joint ∧
      (∫ z, metric Kvel W (X z) (Y z) ∂joint) ≤
        (∫ z, normalizedExtension (fun q => metric Kvel W q (liftVelocity D V E w u z))
          (D.q V E z) ∂euclidLaw D.b (D.W V E)) + B'*Real.exp (-c'*D.b)*countSq w

/-- P2:L3553–3579. Integration of the dual gradient alone, before taking
suprema for the omitted gradients. The enlargement is exponential here. -/
def GradProjectionDirect.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ C α c₀ cPath u₀ a B c Kvel aW BW : ℝ,
      1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath → 0 < u₀ → u₀ ≤ α/16 →
      0 < a → 0 < B → 0 < c → 1 ≤ Kvel → 0 < aW → 0 < BW →
    ∀ P sStar : ℕ, ∃ C' c' b₀ : ℝ, 0 < C' ∧ 0 < c' ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel]
      (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
      (θ : ℝ) (alloc : Allocation g), g.L = L → b₀ ≤ D.b →
      GradObservationInput D h θ alloc C α c₀ cPath P sStar →
    ∀ W W' A, 0 ≤ A →
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
      (∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
        ∀ w, Tangent V w → countSq w/2 ≤ metric Kvel W' V w) →
      (∀ q : Config g.X (d+1), q ∈ chart D.tests.τ →
        ∀ v, Tangent q v → countSq v/2 ≤ metric Kvel W q v) →
      GradObservationLift D W W' Kvel a B c A →
    ∀ f : Config g.X (d+1) → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let F := projectedTest D h f
      let P₀ := gradientCost D.tests D.b Kvel D.incoming.U W f
      let R₀ := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f)
      (∫ V, complexDualSq Kvel W' F V ∂compactLaw D.tests (D.b*θ) U') ≤
        (A+C'*Real.exp (-c'*D.b))*P₀+C'*Real.exp (-c'*D.b)*R₀

/-- P2:L3581–3589. The omitted cost is exponentially small with no
factor counting the number of omission sets. The gain e^{-cb|D|} of p.cpt.omit
(P2:L1894–1918) comes from the reserved bonds, whose rate depends on the tests.
So the tests precede C', c', b₀ (table of choices, P2:L984–997; P2:L3525), and the
reserved penalties are positive above ε (`CompactReservedBonds`). -/
def GradProjectionOmissions.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ C α c₀ cPath u₀ a B c Kvel : ℝ, 1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath →
      0 < u₀ → u₀ ≤ α/16 → 0 < a → 0 < B → 0 < c → 1 ≤ Kvel →
    ∀ t : Tests, (∀ s ≥ t.ε, 0 < t.B t.δ s) →
    ∀ P sStar : ℕ, ∃ C' c' b₀ : ℝ, 0 < C' ∧ 0 < c' ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel]
      (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
      (θ : ℝ) (alloc : Allocation g), g.L = L → b₀ ≤ D.b →
      D.tests = t →
      GradObservationInput D h θ alloc C α c₀ cPath P sStar →
    ∀ W W' A,
      (∀ q : Config g.X (d+1), q ∈ chart D.tests.τ →
        ∀ v, Tangent q v → countSq v/2 ≤ metric Kvel W q v ∧
          metric Kvel W q v ≤ B*countSq v) →
      GradObservationLift D W W' Kvel a B c A →
    ∀ f : Config g.X (d+1) → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let F := projectedTest D h f
      let P₀ := gradientCost D.tests D.b Kvel D.incoming.U W f
      let R₀ := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f)
      omittedGradient D.tests (D.b*θ) U' F ≤ C'*Real.exp (-c'*D.b)*(P₀+R₀)

/-- P2:L3516–3524,L3590. The regular multiplier uses Ecost and the
common enlargement E' is fixed before the strength and period. "The enlargement
and c, C > 0 depend only on n and the fixed local parameters" (P2:L3525): the tests
are fixed before them. -/
def GradProjectionGradient.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ C α c₀ cPath u₀ a B c Kvel aW BW Ecost : ℝ,
      1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath → 0 < u₀ → u₀ ≤ α/16 →
      0 < a → 0 < B → 0 < c → 1 ≤ Kvel → 0 < aW → 0 < BW → 0 ≤ Ecost →
    ∀ t : Tests, (∀ s ≥ t.ε, 0 < t.B t.δ s) →
    ∀ P sStar : ℕ, ∃ C' c' E' b₀ : ℝ, 0 < C' ∧ 0 < c' ∧ Ecost ≤ E' ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel]
      (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
      (θ : ℝ) (alloc : Allocation g), g.L = L → b₀ ≤ D.b →
      D.tests = t →
      GradObservationInput D h θ alloc C α c₀ cPath P sStar →
    ∀ W W' ctrace, 0 ≤ ctrace → 1/2 ≤ lambda (d+1) D.b ctrace →
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
      (∀ q : Config g.X (d+1), q ∈ chart D.tests.τ →
        ∀ v, Tangent q v → countSq v/2 ≤ metric Kvel W q v ∧
          metric Kvel W q v ≤ B*countSq v) →
      (∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
        ∀ w, Tangent V w → countSq w/2 ≤ metric Kvel W' V w) →
      GradObservationLift D W W' Kvel a B c (multiplier (d+1) L D.b ctrace Ecost) →
    ∀ f : Config g.X (d+1) → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let F := projectedTest D h f
      let P₀ := gradientCost D.tests D.b Kvel D.incoming.U W f
      let R₀ := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f)
      gradientCost D.tests (D.b*θ) Kvel U' W' F ≤
        multiplier (d+1) L D.b ctrace E'*P₀+C'*Real.exp (-c'*D.b)*R₀

/-- P2:L3597–3599. The compact residual Poincare inequality follows
from EuclidPoincare and the normalized wall limit. The chart contains the
entire regular truncated support with a margin. -/
def GradResidualPoincare.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ trunc : PassProfile (1/32) (1/16), ∀ γ : ℝ, 0 < γ →
    ∃ B : ℝ, 0 < B ∧
    ∀ (g : Grid) (D : ConditionalData g d)
      (c₁ B₁ a₁ csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ),
      D.trunc = trunc → D.Input c₁ B₁ a₁ csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
    ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ x, ‖(D.centres V x : Amb (d+1))-D.pred V x‖+2*D.tests.σ < D.tests.τ/32) →
      (∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
        D.q V E z ∈ ambientChart (chart (D.tests.τ/2))) →
      (∃ N₀ : ℕ, ∀ m ≥ N₀, EuclidPotential (D.WM V E m) (γ/(g.L : ℝ)^2)) →
      0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V →
    ∀ F : Config g.X (d+1) → ℂ,
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart D.tests.τ)) →
      varL2 (compactResidual D V) F ≤ B*(g.L : ℝ)^2/D.b *
        ∫ q, ∑ x, complexSiteSq F q x ∂compactResidual D V

/-- P2:L3592–3602. Both variance differences are computed using the actual
reverse law. The conditional Poincare input comes from the wall limit
of the strongly convex Euclidean law. -/
def GradProjectionVariance.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ C α c₀ cPath u₀ B Kvel : ℝ, 1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath →
      0 < u₀ → u₀ ≤ α/16 → 0 < B → 1 ≤ Kvel →
    ∀ P sStar : ℕ, ∃ C' b₀ : ℝ, 0 < C' ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel]
      (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
      (θ : ℝ) (alloc : Allocation g), g.L = L → b₀ ≤ D.b →
      GradObservationInput D h θ alloc C α c₀ cPath P sStar →
      (∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
        ∀ F : Config g.X (d+1) → ℂ,
          ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart D.tests.τ)) →
          varL2 (compactResidual D V) F ≤ B/D.b *
            ∫ q, ∑ x, complexSiteSq F q x ∂compactResidual D V) →
    ∀ W, (∀ q : Config g.X (d+1), q ∈ chart D.tests.τ →
      ∀ v, Tangent q v → countSq v/2 ≤ metric Kvel W q v ∧
        metric Kvel W q v ≤ B*countSq v) →
    ∀ f : Config g.X (d+1) → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let F := projectedTest D h f
      let P₀ := gradientCost D.tests D.b Kvel D.incoming.U W f
      let R₀ := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f)
      let loss := varL2 (compactLaw D.tests D.b D.incoming.U) f -
        varL2 (compactLaw D.tests (D.b*θ) U') F
      0 ≤ loss ∧ loss ≤ C'*(P₀/D.b+R₀)

/-- P2:L3723–3725. The empty omission can be included in each site
supremum using metric equivalence. This is the cost needed by deletion. -/
def GradAllOmissionGradients.Stmt : Prop :=
  ∀ (R n : ℕ) [NeZero R], 3 ≤ R →
    ∀ (t : Tests) (b K B : ℝ), 0 < B → CutoffGuards (R := R) (n := n) t →
    ∀ U : Config (Site R R) n → ℝ, 0 < compactZ t b U →
    ∀ W : Matrix (Site R R) (Site R R) ℝ,
      (∀ q : Config (Site R R) n, q ∈ chart t.τ →
        ∀ v, Tangent q v → countSq v/2 ≤ metric K W q v ∧ metric K W q v ≤ B*countSq v) →
    ∀ f : Config (Site R R) n → ℂ,
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) →
      costIntegrable t b K U W f →
      (∑ x, sSup (Set.range (fun D : Finset (Site R R) =>
        ∫ q, complexSiteSq f q x ∂omittedLaw t b U D))) ≤
          (B+1)*gradientCost t b K U W f

end
end SigmaModel



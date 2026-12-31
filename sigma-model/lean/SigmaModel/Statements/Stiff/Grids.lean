module

public import SigmaModel.Defs.Stiff.Comparison
public import SigmaModel.Statements.Stiff.Regular
public import SigmaModel.Statements.Pred.Assembly

/-!
# p.grad.grids, P2:L2746–2757, proof L2760–2940
Separate the comparison of increments, the localized Hessian comparison and
the two perturbations of the prediction (kernel and interval lengths).
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix ENNReal

namespace SigmaModel

noncomputable section

/-- P2:L2873–2885. The input history comparison is the output of
HistoryMatchedIncrement, including the short margins. The margin can be
increased after δ, but it has a logarithmic lower threshold. The side is large in terms of the
quadratic bounds, so that the disks about the centres stay inside the chart (P2:L2789–2796). -/
def GridIncrement.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ →
  ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∃ rate : ℝ, 0 < rate ∧
  ∀ η csp : ℝ, 0 < η → η < rate → 0 < csp →
  ∃ L₀ : ℕ, 1000000 < L₀ ∧
  ∀ L ≥ L₀, 8 ≤ L*min csp η →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ Cmargin : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧ 0 < Cmargin ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j : ℕ, ∀ Ader : ℕ → ℝ, ∀ Ch ch : ℝ, 0 < Ch → 0 < ch →
  ∃ smin : ℕ, L^2 ≤ smin ∧ 1000*(j+L+2) ≤ smin ∧
    (smin : ℝ) ≤ Cmargin*(1+j+L^2+|Real.log tests.τ|+|Real.log tests.σ|) ∧
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ s₀ ≥ smin, ∀ g g' : Grid, g.L = L → g'.L = L →
    100*s₀ ≤ min g.coarse g'.coarse →
    ∀ (D : ConditionalData g d) (D' : ConditionalData g' d),
      D.φ = φ → D'.φ = φ → D.tests = tests → D'.tests = tests →
      D.b = D'.b → b₀ ≤ D.b →
      D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
      D'.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
      ∀ same : Bool,
        (same = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
        (same = false → 4*g.fine ≤ g'.fine ∧ 4*g.coarse ≤ g'.coarse ∧
          g'.remainder = 0) →
        IncrementMatch same tests.τ 1 η s₀ D.incoming.U D'.incoming.U →
        CentreAgreement D D' same (s₀/100) →
        HistoryIncrement D D' same Ch ch vh →
        ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
          IncrementMatch same tests.τ 1 η s₀ (D.output θ) (D'.output θ)

/-- P2:L2887–2895. The output rate is chosen before s₀ and L.
Central polarization applies also to repeated labels x=y. -/
def IncrementHessian.Stmt : Prop :=
  ∀ η cK : ℝ, 0 < η → 0 < cK →
  ∃ a : ℝ, 0 < a ∧
  ∀ n : ℕ, 3 ≤ n → ∀ τ B C csp : ℝ, 0 < τ → 0 < B → 0 < C → 0 < csp →
  ∀ s₀ : ℕ, ∃ CL : ℝ, 0 < CL ∧
  ∀ R R' : ℕ, ∀ [NeZero R] [NeZero R'], 3 ≤ R → 4*R ≤ R' →
  ∀ (U : Config (Site R R) n → ℝ) (U' : Config (Site R' R') n → ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) (κ : Lattice → ℝ),
    IsRegularEnergy τ C csp U → IsRegularEnergy τ C csp U' →
    IsScalarHessian U K → IsScalarHessian U' (planeFold R' (convKer κ)) →
    Summable (fun y => |κ y| * Real.exp (2*cK*stepNorm y)) →
    (∀ x, |κ x| ≤ B*Real.exp (-2*cK*stepNorm x)) →
    (∀ x y, |K x y| ≤ B*Real.exp (-2*cK*siteDist x y)) →
    ReferenceSymmetry τ U' → IncrementMatch false τ 1 η s₀ U U' →
    ∀ x y, |K x y - planeFold R (convKer κ) x y| ≤
      CL * Real.exp (-a*(cutDistance x + siteDist x y : ℝ))

/-- The lifted fixed-Q and changed-interval comparisons. Uniform constants
depend on the reference class and prediction constants only. P2:L2897–2933.
The bound includes the case of no long intervals. -/
def GridPredictionComparison.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ c B a h : ℝ, 0 < c → 0 < B → 0 < a → 0 < h →
  ∃ rate : ℝ, 0 < rate ∧
  ∀ cK α A E : ℝ, 0 < cK → cK < h/4 → 0 < α → α < min (cK/8) rate →
    0 < A → 0 < E →
  ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ (g gbar : Grid), g.Legal → gbar.Legal → gbar.L = g.L → gbar.remainder = 0 →
    L₀ ≤ g.L →
  ∀ (K : Matrix g.X g.X ℝ) (κ : Lattice → ℝ),
    PlaneForm c B (h/2) (convKer κ) →
    K.transpose = K → (∀ x, ∑ y, K x y = 0) →
    StripBound g.L α A E cK K (planeFold g.fine (convKer κ)) →
    ∀ C₁ Cbar : Lattice → Lattice → ℝ,
      g.IsLiftInverse φ (liftedK g.fine κ K) C₁ →
      gbar.IsLiftInverse φ (convKer κ) Cbar →
      PlanePredictionBound g φ C₁ a B → PlanePredictionBound gbar φ Cbar a B →
      (∀ x y, |C₁ x y| + |Cbar x y| ≤
        B*(g.L : ℝ)^2*Real.exp (-a*stepNorm (x-y)/g.L)) →
      PredictionComparison g gbar φ C₁ Cbar α rate C

/-- P2:L2935–2940. Comparison of the Schur corrections uses both spatial
locality and inverse-strength smallness. A,E are fixed before L, while the
threshold may depend on the increment margin and local rules. -/
def GridStrip.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ c B a h η : ℝ,
    0 < c → 0 < B → 0 < a → 0 < h → 0 < η →
  ∃ rate C : ℝ, 0 < rate ∧ 0 < C ∧
  ∀ cK csp α : ℝ, 0 < cK → cK < min (h/4) rate → 0 < csp → 8*csp < cK →
    0 < α → α < min (cK/8) rate →
  ∃ A E : ℝ, 0 < A ∧ 0 < E ∧
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L ≥ L₀, ∀ (d : ℕ), 2 ≤ d →
  ∀ τ C_L Creg : ℝ, 0 < τ → 0 < C_L → 0 < Creg →
  ∀ s₀ : ℕ, ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ (g gbar : Grid) (I : Incoming g (d+1)) (Ibar : Incoming gbar (d+1)),
    g.L = L → g.Legal → gbar.Legal → gbar.L = L → gbar.remainder = 0 →
    4*g.fine ≤ gbar.fine → 4*g.coarse ≤ gbar.coarse →
    ∀ F κ κ₀ κ' κ₀' (b θ : ℝ), b₀ ≤ b → 1/2 ≤ θ → θ ≤ 2 →
    ∀ M M' p,
    StepAssumptions g gbar I Ibar F κ κ₀ h C_L b τ csp η α A E cK M M' p s₀ →
    PlaneForm c B (h/2) (convKer κ) →
    ∀ Cbar : Lattice → Lattice → ℝ, gbar.IsLiftInverse φ (convKer κ) Cbar →
      PlanePredictionBound gbar φ Cbar a B →
      (∀ x y, |Cbar x y| ≤ B*(L : ℝ)^2*Real.exp (-a*stepNorm (x-y)/L)) →
    ∀ (K' : Matrix g.Y g.Y ℝ) (Kbar' : Matrix gbar.Y gbar.Y ℝ)
      (U' : Config g.Y (d+1) → ℝ) (Ubar' : Config gbar.Y (d+1) → ℝ),
      StepRegular τ csp (θ*b) M M' p U' K' →
      StepRegular τ csp (θ*b) M M' p Ubar' Kbar' →
      IsRegularEnergy τ Creg csp U' → IsRegularEnergy τ Creg csp Ubar' →
      IncrementMatch false τ 1 η s₀ U' Ubar' →
      ReferenceSymmetry τ Ubar' →
      ReferenceBound F h C_L (θ*b) κ' κ₀' →
      Kbar' = planeFold gbar.coarse (convKer κ') →
      driftStripNorm (fun y => θ * κ' y - LiftSchur gbar φ Cbar 0 y) h ≤
        ENNReal.ofReal (C_L/b) →
      (∀ Y Z, |(θ • K' - GridSchur g φ I.K) Y Z| ≤
        C_L/b * Real.exp (-4*cK*siteDist Y Z)) →
      StripBound L α A E cK K' (planeFold g.coarse (convKer κ'))

end
end SigmaModel

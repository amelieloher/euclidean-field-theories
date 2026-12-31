module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Statements.Del.Residual

/-!
# p.del.reverse, u.del.min, u.del.tiltCov
P2:L3742–3846. The regular minimum is a witness, distinct from the
finite-range residual centre. The Markov kernel is fixed before the test.
The increment bound e.clk.inc (P2:L2325, used at L3794) is a hypothesis: it does
not follow from StepRegular and Hist.Incoming.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

/-- P2:L3762–3765 and L3122–3125. The estimate continues to hold for a
constant coarse field, and below the thermal scale. The constants precede the
centre and history constants: in `Del.Rules` the number Cquad is chosen before
τzero and T, hence before δ, on which Ader and j depend. The block side is large in terms of
the profile, the quadratic form and the precision bounds (P2:L984–988, L2340–2352): otherwise
the predicted field may leave the chart, where the energy is not controlled. -/
def DelMinimumPrediction.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ : ℝ → ℝ, IsBump φ → ∀ c B a csp : ℝ,
    0 < c → 0 < B → 0 < a → 0 < csp →
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (M' p : ℝ) (M : ℕ → ℝ),
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ (Cc ac Ch ch vh : ℝ) (Ader : ℕ → ℝ) (j : ℕ) (g : Grid) (D : ConditionalData g d),
      g.L = L → D.φ = φ → D.tests.τ ≤ τ₀ → D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ Sstar, g.MinimumFamily D.φ D.b D.tests.τ D.incoming Sstar →
    ∀ V ∈ chart (4*D.tests.τ), ∀ dv : ℝ, 0 ≤ dv →
      (∀ e : Bond g.coarse, chord V e ≤ dv) →
      ∀ x, ‖(Sstar V x : Amb (d+1)) - g.predict D.φ D.incoming.K V x‖ ≤ C*dv^2

/-- P2:L3820–3823. The same weighted deletion covariance is used for the
two no-noise stages and both tilts in the paired reverse construction. -/
def DelTiltCovariance.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
      1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ (f h : d.Collection → ℂ), Measurable f → Measurable h →
      boundedTest f → boundedTest h →
    ∀ o u, 0 ≤ u → u ≤ α/16 →
      ‖histCov (d.π E r) h f‖^2 ≤
        4 * d.form E r (spatialWeight d o u) f *
          d.form E r (fun g => (spatialWeight d o u g)⁻¹) h

/-- B_{i,o} of P2:L3733. The first term uses the actual restored-input law. -/
noncomputable def DelReverseCost {g : Grid} [LinearOrder g.TestLabel]
    (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (u c : ℝ) (f : Config g.X 3 → ℂ) (o : g.Y) (V : Config g.Y 3) : ℝ :=
  (∫ q, ∫ γ, ∑ x, Real.exp (-u*siteDist o (g.index x)) *
    complexSiteSq f (Collection.undo γ (q,V)).1 x ∂p.π ∅ (q,V) ∂compactResidual D V) +
  Real.exp (-c*D.b) * residualRemoval D p u (some o) f V

def DelPairedReverse.Stmt : Prop :=
  ∀ (L : ℕ), 10 ≤ L →
    ∀ (tests : Tests), tests.Valid →
    ∀ (c B a csp M' power Cc ac Ch ch vh agr Cmove cDrop cPath αHist Ctail ctail atail : ℝ)
      (M Ader : ℕ → ℝ) (j s₀ Pmove : ℕ),
      0 < c → 0 < B → 0 < a → 0 < csp → 0 < ac → 0 < ch → 0 < vh → 0 < agr →
      1 ≤ Cmove → 0 < cDrop → 0 < cPath → 0 < αHist →
      0 < Ctail → 0 < ctail → 0 < atail →
    ∃ u₀ c₀ C₀ t₀ : ℝ, 0 < u₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < t₀ ∧
      t₀ < tests.τ/100 ∧
    ∀ u cDel : ℝ, 0 < u → u ≤ u₀ → 0 < cDel → cDel ≤ c₀ →
    ∀ eps acc : ℝ, 0 < eps → eps < 1 → 0 < acc → acc ≤ t₀ →
    ∀ radius : ℕ, ∃ C c₁ H₀ : ℝ, 0 < C ∧ 0 < c₁ ∧ 1 ≤ H₀ ∧
    ∀ g : Grid, g.L = L → ∀ [LinearOrder g.TestLabel],
    ∀ (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
      (θ : ℝ) (alloc : Allocation g),
      D.tests = tests → D.b = p.b → H₀ ≤ D.b →
      CutoffGuards (R := g.fine) (n := 3) tests →
      CutoffGuards (R := g.coarse) (n := 3) tests →
      D.Input c B a csp M' power Cc ac Ch ch vh M Ader j →
      IncrementMatch true tests.τ 1 agr s₀ D.incoming.U D.incoming.U →
      p.Z ∅ = D.Z → RuleProperties p Cmove Pmove cDrop cPath →
      RuleSmooth p Cmove Pmove →
      Incoming p Cmove Pmove αHist s₀ →
      ObservationStep g p D.φ tests D.incoming.U D.centres θ alloc →
      alloc.Bounds → 1/2 ≤ θ → θ ≤ 2 →
    ∀ Sstar, CompactCentreEstimates g D.φ D.incoming D.b tests.τ tests.kpen
      tests.δ tests.σ Cc ac Ader j Sstar D.centres →
    DelResidualControl D Sstar Ctail ctail atail →
    ∀ (o : g.Y) (A W : Finset g.Y), o ∈ A → A ∪ W ⊆ ball o radius →
      let w := Nat.ceil (C₀*(1+Real.log ((2+(A.card : ℝ))/(eps*acc))))
      let revLaw := fun V => ((compactResidual D V).bind fun q =>
        (p.weights ∅).reverse (q,V))
      ∃ κ : Kernel (Config g.Y 3 × Config g.Y 3) (Config g.X 3 × Config g.X 3),
        IsMarkovKernel κ ∧
        ∀ V V', Ecut tests.rate V < 8*tests.T → Ecut tests.rate V' < 8*tests.T →
        agreesOff A V V' →
        (∀ᵐ z ∂κ (V,V'),
          (∀ x, g.index x ∉ neighbourhood A w → z.1 x = z.2 x) ∧
          ∀ x, g.index x ∈ W →
            dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (z.2 x) (Sstar V' x) ≤ acc) ∧
        (κ (V,V')).map Prod.fst ≤ ENNReal.ofReal (1+C*Real.exp (-c₁*D.b)) • revLaw V ∧
        (κ (V,V')).map Prod.snd ≤ ENNReal.ofReal (Real.exp (eps*D.b)) • revLaw V' ∧
        ∀ f : Config g.X 3 → ℂ, Measurable f → boundedTest f →
          ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart tests.τ)) →
          ‖projectedTest D p f V - projectedTest D p f V' -
            ∫ z, (f z.1 - f z.2) ∂κ (V,V')‖^2 ≤
            C*Real.exp (eps*D.b) *
              (DelReverseCost D p u cDel f o V + DelReverseCost D p u cDel f o V')

end SigmaModel

module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Statements.Grad.Velocity
public import SigmaModel.Statements.Stiff.Inverse

/-!
# l.grad.lift, p.grad.velocity, t.grad.project on one step (P2:L3089–3602)
The numbered results of Section 7 on one step of the literal conditional data, with all
constants in the order of the paper. They are proved in `StepAssembly` from the named
statements of this section and of Section 6.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Hist
open scoped ContDiff NNReal ENNReal Topology

namespace SigmaModel

noncomputable section

/-- l.grad.lift with p.grad.velocity on one step of the literal conditional data
(P2:L3150–3188, L3314–3318, L3457–3464). The output is the input of the projection.
The positivity of the regular factor and the centre guard are hypotheses. -/
def GradStepLift.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh aW BW : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh → 0 < aW → 0 < BW →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ a' : ℝ, 0 < a' ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ M M' p Cc ac Ctrace : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac → 0 < Ctrace →
  ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kvel ≥ K₀,
  ∃ τ₀ σ₀ Ecost : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧ 0 < Ecost ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
  ∃ b₀ B' c' : ℝ, 1 ≤ b₀ ∧ 0 < B' ∧ 0 < c' ∧
  ∀ (g : Grid), g.L = L → ∀ (D : ConditionalData g d), D.φ = φ → D.tests = tests →
    D.trunc = trunc → D.radial = radial → D.wallCut = wallCut →
    HEq D.penCut penCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    (∀ V ∈ chart tests.τ,
      0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V ∧
      ∀ x, ‖(D.centres V x : Amb (d+1))-D.pred V x‖+2*tests.σ < tests.τ/32) →
    ∀ (W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ) (ctrace : ℝ),
      0 ≤ ctrace → ctrace ≤ Ctrace →
      GradWeightTransport g (d+1) D.b ctrace (g.P D.φ D.incoming.K)
        (g.C D.φ D.incoming.K) W W' →
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
      (∀ Y, ∑ Z, Real.exp (aW*siteDist Y Z)*|W' Y Z| ≤ BW) →
      GradObservationLift D W W' Kvel a' B' c' (multiplier (d+1) L D.b ctrace Ecost)

/-- t.grad.project on one step of the literal conditional data: both lines, with the
regularity of the projected test (P2:L3493–3527, L3553–3602). The order of the constants
is that of the paper: rates and L, K_vel, then τ, σ, the tests, the history rules, and
then E', B', c' and the strength threshold b₀. The projected test is measurable on the chart, as
in `GradProjectedRegularity`. -/
def GradStepProject.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh aW BW : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh → 0 < aW → 0 < BW →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ M M' p Cc ac Ctrace : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac → 0 < Ctrace →
  ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kvel ≥ K₀,
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
  (∀ s ≥ tests.ε, 0 < tests.B tests.δ s) →
  ∀ C α c₀ cPath u₀ : ℝ, 1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath → 0 < u₀ → u₀ ≤ α/16 →
  ∀ P sStar : ℕ, ∃ E' B' c' b₀ : ℝ, 0 < E' ∧ 0 < B' ∧ 0 < c' ∧ 1 ≤ b₀ ∧
  ∀ (g : Grid) [LinearOrder g.TestLabel], g.L = L → ∀ (D : ConditionalData g d),
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial → D.wallCut = wallCut →
    HEq D.penCut penCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    (∀ V ∈ chart tests.τ,
      0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V ∧
      ∀ x, ‖(D.centres V x : Amb (d+1))-D.pred V x‖+2*tests.σ < tests.τ/32) →
    ∀ (h : StepData g.X g.Y g.Y g.TestLabel (d+1)) (θ : ℝ) (alloc : Allocation g),
      GradObservationInput D h θ alloc C α c₀ cPath P sStar →
    ∀ (W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ) (ctrace : ℝ),
      0 ≤ ctrace → ctrace ≤ Ctrace → 1/2 ≤ lambda (d+1) D.b ctrace →
      GradWeightTransport g (d+1) D.b ctrace (g.P D.φ D.incoming.K)
        (g.C D.φ D.incoming.K) W W' →
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
      (∀ Y, ∑ Z, Real.exp (aW*siteDist Y Z)*|W' Y Z| ≤ BW) →
    ∀ f : Config g.X (d+1) → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let F := projectedTest D h f
      let P₀ := gradientCost D.tests D.b Kvel D.incoming.U W f
      let R₀ := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f)
      let loss := varL2 (compactLaw D.tests D.b D.incoming.U) f -
        varL2 (compactLaw D.tests (D.b*θ) U') F
      Measurable ((chart D.tests.τ).indicator F) ∧
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart D.tests.τ)) ∧
      costIntegrable D.tests (D.b*θ) Kvel U' W' F ∧
      removalIntegrable D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f) ∧
      gradientCost D.tests (D.b*θ) Kvel U' W' F ≤
        multiplier (d+1) L D.b ctrace E'*P₀+B'*Real.exp (-c'*D.b)*R₀ ∧
      0 ≤ loss ∧ loss ≤ B'*(P₀/D.b+R₀)

end
end SigmaModel

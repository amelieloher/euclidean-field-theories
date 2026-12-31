module

public import SigmaModel.Defs.Gap.Split
public import SigmaModel.Defs.Cal.Reference

/-!
# The chain readout of t.gap.lower split by parts: chains, predictions, reverse kernels, residuals
P2:L2947–3064, L2363–2379, L3766–3774, L1864–1890, L2784–2798, L3842–3845.
`GapChainSetup.Stmt` is the only existence statement for chains. The others, here and in
`SigmaModel.Statements.Gap.SplitGrad`, are universal over its chains, so that they speak about
one and the same chain. Together with the sampling statements of Cal they give
`GapChainReadout.Stmt`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- (S1) The only existence statement, parts Stiff + Moves + Ends (P2:L2947–3064 with L1463–1469,
L1509–1536, L1769, L4573, L4596–4604). It is t.grad.scales with everything the construction gives:
the chord a₂, the path chord and the mesh thresholds are given first; the pass threshold T is small
against tau; both chains carry matched and symmetric marked rules, and the terminal rule family is
available at each level. The rate `ac` of the finite-range centres can be taken below any positive
function `acMax` of the rest of the core (their bounds become weaker when it decreases). The
matrices of consecutive levels satisfy the Schur relation of P2:L2594–2605.
No test function and no spectral assertion occurs. -/
def GapChainSetup.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a →
  ∀ P : Cal.Rules → Prop, Cal.ForLargeRules P →
  ∀ acMax : Cal.RuleCore → ℝ, (∀ k, 0 < acMax k) →
  ∀ (chordMin : ℝ) (meshMin : ℝ → ℕ) (pathChord : ℝ → ℝ),
  ∃ (L : ℕ) (r : Del.Rules n L),
    (calRules r a).Valid ∧ P (calRules r a) ∧
    r.ac ≤ acMax {(calRules r a).toRuleCore with ac := 1} ∧
    chordMin ≤ r.a₂ ∧ meshMin r.a₂ ≤ r.t.mesh ∧ 8*r.t.T ≤ (r.t.τ/16)^Compact.p ∧
    (∀ m, 0 < r.Ader m) ∧ 1000*(r.j+L+2) ≤ r.s₀ ∧ 0 < r.pathSpeed ∧
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ β ≥ β₀, ∀ R : ℕ, 3 ≤ R → a*rBeta n β ≤ R →
      ∃ hs : (r.schedule H β R).Valid, ∃ D : Chain (r.schedule H β R) hs,
        (calRules r a).ChainInput D ∧ D.SchurError r.φ r.CL r.csp ∧ Gap.StageClause r D ∧
        TerminalMargin (r.schedule H β R) hs r.t (pathChord r.a₂) r.s₀ ∧
        D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ ∧
        ∀ ref : Bool, ∃ A : Cal.Appendix (r.schedule H β R) ref, (calRules r a).AppendInput D A

/-- (S2) Part Pred: the constants of the predictions. P2:L2363–2379, L3766–3774. They are meant
to be chosen from the core only: the last inequality forbids a growth as tau decreases. The rate
in e.del.agr (P2:L3771–3774) and in the first derivative of the minimum is the one of the minimum
itself, a function `acMax` of the core without the rate of the finite-range centres; it is used at
the rate `ac`, so `ac` must not exceed it. The matrix clause reads the Schur relation of the
chain, P2:L2594–2605. -/
def GapChainPrediction.Stmt : Prop :=
  ∃ acMax : Cal.RuleCore → ℝ, (∀ k, 0 < acMax k) ∧
  Cal.ForLargeRules fun rc => rc.ac ≤ acMax {rc.toRuleCore with ac := 1} →
    ∃ Cpred Cquad : ℝ, 1 ≤ Cpred ∧ 1 ≤ Cquad ∧
      Cpred / rc.L < (rc.L : ℝ)^(-(9/10 : ℝ))/3 ∧
      Cpred / (rc.L : ℝ)^2 < (rc.L : ℝ)^(-(9/5 : ℝ))/2 ∧
      Cquad*(rc.t.τ/16)*(rc.L : ℝ)^(9/10 : ℝ)+2*(rc.t.τ/16) ≤ 2/3 ∧
    ∀ (n L : ℕ) (r : Del.Rules n L) (a : ℝ), calRules r a = rc →
      r.Cpred = Cpred → r.Cquad = Cquad →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D →
      D.SchurError r.φ r.CL r.csp → Gap.PredictionClause r D

/-- (S3) Part Hist: the reverse kernels, given by their formulas on the whole enlarged chart
and by any fixed value off it. P2:L1864–1890, L3492–3496. -/
def GapChainReverse.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Del.Rules n L), r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), r.ChainValid D →
      ∃ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K

/-- (S4) Part Del: the residual controls at three components, P2:L2784–2798, L3842–3845.
DelResidualBridge.Stmt gives them for the conditional data of each step. -/
def GapChainResidual.Stmt : Prop :=
  Cal.ForLargeRules fun rc =>
    ∃ Ch ch vh Ctail ctail atail : ℝ, 0 < Ch ∧ 0 < ch ∧ 0 < vh ∧ 0 < Ctail ∧ 0 < ctail ∧ 0 < atail ∧
    ∀ (L : ℕ) (r : Del.Rules 3 L) (a : ℝ), calRules r a = rc → r.Ch = Ch → r.ch = ch → r.vh = vh →
      r.Ctail = Ctail → r.ctail = ctail → r.atail = atail →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D → Gap.StageClause r D →
      DelThreeControls r D

end SigmaModel

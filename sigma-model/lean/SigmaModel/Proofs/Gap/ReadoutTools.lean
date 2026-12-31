module

public import SigmaModel.Defs.Gap.Split
public import SigmaModel.Defs.Cal.Reference
public import SigmaModel.Statements.Grad.Assembly

/-!
# Elementary facts for the chain readout of t.gap.lower
P2:L6246–6297. Assembly of `ChainValid` from the clauses of the parts and signs of the costs.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

section Clauses
variable {n L : ℕ} (r : Del.Rules n L) {H β : ℝ} {R : ℕ}
  {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs)

/-- The hypotheses of the chain in Cal together with the three clauses of the other parts give
`Del.Rules.ChainValid`. -/
theorem Gap.chainValid_of (a : ℝ) (h : (calRules r a).ChainInput D)
    (h₁ : Gap.StageClause r D) (h₂ : Gap.MetricClause r D) (h₃ : Gap.PredictionClause r D) :
    r.ChainValid D := by
  obtain ⟨-,-,-,-,-,-,hh,hl,ho,hc,-,hg,-⟩ := h
  refine ⟨hh,hl,ho,hc,fun ref i => ⟨(hg ref i).1,(hg ref i).2.1⟩,h₂,fun i => ?_,h₁.2.1,h₁.2.2⟩
  exact ⟨(h₁.1 i).1,(h₁.1 i).2,h₃ i⟩

end Clauses

/-- The clause at three components in the form printed in `GapChainReadout.Stmt`. -/
theorem Gap.threeClause {n L : ℕ} (r : Del.Rules n L) (S : Cal.Samplers n) {H β : ℝ} {R : ℕ}
    (hs : (r.schedule H β R).Valid) (D : Chain (r.schedule H β R) hs) : Gap.ThreeControls r D →
    ∀ h3 : n = 3, (show Prop from by subst n; exact DelThreeControls r D) := by
  intro h h3
  subst h3
  exact h rfl

/-- The gradient cost of a level is nonnegative. -/
theorem Gap.Pcost_nonneg {s : Schedule} {hs : s.Valid} (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests)
    (Kvel : ℝ) (K : ReverseKernels s hs false) (f : Config (s.LevelSite false 0) s.n → ℂ)
    (i : Fin (s.J+1)) : 0 ≤ Pcost D φ t Kvel K f i := by
  let := s.levelNeZero hs false i
  exact gradCost_nonneg _ _ _ _ _ _

/-- The removal cost of a step is nonnegative. -/
theorem Gap.Rcost_nonneg {s : Schedule} {hs : s.Valid} (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests)
    (K : ReverseKernels s hs false) (f : Config (s.LevelSite false 0) s.n → ℂ)
    (u : ℝ) (i : Fin s.J) : 0 ≤ Rcost D φ t K f u i := by
  let := (D.steps false i).order
  let : NeZero (s.sideAt false i.succ) := s.levelNeZero hs false i.succ
  unfold Rcost
  dsimp only
  apply gradRemovalCost_nonneg
  intro o V
  exact integral_nonneg fun q => gradHistoryRemoval_nonneg _ _ _ _ _

/-- `GapChainResidual.Stmt`, read at the rules of one chain: its threshold for the three-component
clause, and no condition at other dimensions. -/
theorem Gap.threeControls_of {n L : ℕ} (r : Del.Rules n L) (a : ℝ) (rc : Cal.Rules)
    (hcal : calRules r a = rc)
    (hres : ∀ (L : ℕ) (r' : Del.Rules 3 L) (a : ℝ), calRules r' a = rc →
      r'.Ch = r.Ch → r'.ch = r.ch →
      r'.vh = r.vh → r'.Ctail = r.Ctail → r'.ctail = r.ctail → r'.atail = r.atail →
      ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r'.schedule H β R).Valid)
        (D : Chain (r'.schedule H β R) hs), (calRules r' a).ChainInput D → Gap.StageClause r' D →
        DelThreeControls r' D) :
    ∃ Ht : ℝ, 1 ≤ Ht ∧ ∀ H ≥ Ht, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D → Gap.StageClause r D →
      Gap.ThreeControls r D := by
  by_cases h3 : n = 3
  · subst n
    obtain ⟨Ht,hHt,h⟩ := hres L r a hcal rfl rfl rfl rfl rfl rfl
    exact ⟨Ht,hHt,fun H hH β R hs D h1 h2 _ => h H hH β R hs D h1 h2⟩
  · exact ⟨1,le_rfl,fun _ _ _ _ _ _ _ _ h => absurd h h3⟩

end SigmaModel

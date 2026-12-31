module

public import SigmaModel.Defs.Gap.Split
public import SigmaModel.Statements.Gap.Summation

/-!
# The chain readout of t.gap.lower split by parts: the statements of Grad
P2:L2959–2970, L3329–3602, L3606–3675. Gradient products, the first step and the projection,
all universal over the chains of `GapChainSetup.Stmt`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- (S5) Part Grad: gradient products on the chain, P2:L3467–3492, with the clock P2:L2959–2970.
From ClockBounds, GradChainClock, GradChainProduct and GradReferenceWeights. -/
def GapChainScale.Stmt : Prop :=
  Cal.ForLargeRules fun rc =>
    ∀ (n L : ℕ) (r : Del.Rules n L) (a : ℝ), calRules r a = rc → r.Valid →
    ∀ E' : ℝ, 0 ≤ E' → ∃ B H₀ : ℝ, 1 ≤ B ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), r.ChainValid D →
      GapScaleControl n L (r.schedule H β R).J B H β (fun i => D.b (i : ℕ)) (chainProduct D r.φ E')

/-- (S6) Part Grad: the first step, P2:L3606–3675 (GradInitialGradient, GradInitialVariance). The
path maps of the first stage are in `Cal.Rules.ChainInput`, the reserved bond penalties in the
validity of the calibrated rules. -/
def GapChainInitial.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Del.Rules n L) (a : ℝ), r.Valid → (calRules r a).Valid →
    ∃ B H₀ : ℝ, 1 ≤ B ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D → r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    letI : NeZero ((r.schedule H β R).sideAt false 0) := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      0 ≤ Ecost hs f ∧ Pcost D r.φ r.t r.Kvel K f 0 ≤ B*Ecost hs f ∧
      varL2 (torusLaw β ((r.schedule H β R).sideAt false 0)
        ((r.schedule H β R).sideAt false 0) n) f -
        levelVar D r.t K f 0 ≤ B*Ecost hs f/β

/-- (S7) Part Grad: t.grad.project on every step, P2:L3516–3524, L3575–3602, with the velocity
estimate P2:L3329–3464. The metric constant is chosen after the core and before tau, and uMax, cMax
before E' and B. The removal cost increases when u decreases, hence cMax does not depend on u.
The path maps and the rotation equivariance of the stages are in `Cal.Rules.ChainInput`. -/
def GapChainProjection.Stmt : Prop :=
  Cal.ForLargeRules fun rc =>
    ∃ Kvel metricBound : ℝ, 1 ≤ Kvel ∧ 1 ≤ metricBound ∧
    ∀ (n L : ℕ) (r : Del.Rules n L) (a : ℝ), calRules r a = rc →
      r.Kvel = Kvel → r.metricBound = metricBound →
    (∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D → Gap.MetricClause r D) ∧
    (r.Valid →
      ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧ uMax ≤ r.α/32 ∧
      ∀ u c : ℝ, 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
      ∃ E' B H₀ : ℝ, 0 ≤ E' ∧ 1 ≤ B ∧ 1 ≤ H₀ ∧
      ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
        (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D → r.ChainValid D →
      ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
      letI := (r.schedule H β R).levelNeZero hs false 0
      ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ, Measurable f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        let P₀ := Pcost D r.φ r.t r.Kvel K f
        let R₀ := Rcost D r.φ r.t K f u
        let V := levelVar D r.t K f
        let G := chainProduct D r.φ E'
        ∀ i : Fin (r.schedule H β R).J,
          P₀ i.succ ≤ G (i.val+1)/G i.val * P₀ i.castSucc + B*Real.exp (-c*D.b i.val)*R₀ i ∧
          V i.castSucc - V i.succ ≤ B*(P₀ i.castSucc/D.b i.val + R₀ i))

end SigmaModel

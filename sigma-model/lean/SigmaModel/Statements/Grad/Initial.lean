module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Statements.Hist.Prefix
public import SigmaModel.Defs.Moves.Rules

/-!
# u.grad.initialPath, l.grad.initial/site, l.grad.initial/variance,
# l.grad.initial/gradient
P2:L3606–3675. The first step has no auxiliary observation.
Prefix estimates apply uniformly over imposed successes, even in n=3.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist
open scoped ContDiff ENNReal

namespace SigmaModel

noncomputable section

/-- P2:L3633–3638. Integrating derivatives along each fractional path gains
b^{-1}. The same lemma is used at subsequent path steps, P2:L3719.
PathMaps supplies smoothness and the bounded speed of the actual marked path. -/
def GradPrefixPathCost.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ C c₀ cPath : ℝ, 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ P : ℕ, ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ h : StepData X Y (Site R R) J n, b₀ ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P → h.hasPaths = true →
      (∀ j, (h.rules j).PathMaps C) →
    ∀ o : PrefixOrder h, PrefixOrder.Good h o →
      (∀ t j, MeasurableSet {z : State X Y n × h.Word | o.occurs h t j z.2}) →
      (∀ t j, Measurable (o.pair h t j)) →
      (∀ t j, Measurable (fun z : ℝ × (State X Y n × h.Word) =>
        o.path h t j z.1 z.2)) →
    ∀ U : Set (Config X n), MeasurableSet U → Prod.fst '' h.running ⊆ U →
    ∀ f : Config X n → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (Prod.fst '' h.chart)) →
      (∀ x D, Integrable (fun q => complexSiteSq f q x) (h.omittedInputOn U D)) →
    ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
      (∫ z, ‖f z.1-f z.2‖^2 ∂o.pairLaw h F t j) ≤
        B/h.b*Real.exp (-c*h.b*(t-1 : ℕ)) *
          ∑ x : X, if h.block x ∈ (h.rules j).moving then
            sSup (Set.range (fun D : Finset X =>
              ∫ q, complexSiteSq f q x ∂h.omittedInputOn U D)) else 0

def GradInitialInput {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
    (h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n)
    (tests : Tests) (C α c₀ cPath : ℝ) (P sStar : ℕ) : Prop :=
  CutoffGuards (R := R) (n := n) tests ∧ InitialStep h tests ∧
    RuleProperties h C P c₀ cPath ∧ RuleSmooth h C P ∧ Hist.Incoming h C P α sStar ∧
    ∀ j, (h.rules j).PathMaps C

/-- P2:L3617–3618,L3640–3650. Includes the unit-weight deletion cost for
variance and the site-centered inequality for every omission, even empty.
The reserved penalties are positive above ε, as p.cpt.omit needs (P2:L1894–1918);
this does not follow from `Tests.Valid`. -/
def GradInitialRemoval.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ tests : Tests,
    (∀ s ≥ tests.ε, 0 < tests.B tests.δ s) →
    ∀ C α c₀ cPath u₀ : ℝ, 1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath →
      0 < u₀ → u₀ ≤ α/16 →
    ∀ P sStar : ℕ, ∃ B b₀ : ℝ, 0 < B ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
    ∀ h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₀ ≤ h.b →
      GradInitialInput h tests C α c₀ cPath P sStar →
    ∀ f : Config (Site R R) n → ℂ,
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      let U := initialEnergy h.b (fun q => h.Z ∅ (spinState q))
      let Rcost := fun o => initialRemoval h u₀ o f
      removalIntegrable tests h.b U Rcost ∧
      removalCost tests h.b U Rcost ≤ B*microscopicEnergy h.b f/h.b ∧
      ∀ o, sSup (Set.range (fun D : Finset (Site R R) =>
        ∫ q, Rcost (some o) q ∂omittedLaw tests h.b U D)) ≤
          B/h.b*∑ x, Real.exp (-u₀*siteDist o x)*
            ∫ q, complexSiteSq f q x ∂torusLaw h.b R R n

/-- P2:L3613,L3652–3657. Only total variance and the unit-weight history
energy inequality are needed. -/
def GradInitialVariance.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ tests : Tests,
    (∀ s ≥ tests.ε, 0 < tests.B tests.δ s) →
    ∀ C α c₀ cPath u₀ : ℝ, 1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath →
      0 < u₀ → u₀ ≤ α/16 →
    ∀ P sStar : ℕ, ∃ B b₀ : ℝ, 0 < B ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
    ∀ h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₀ ≤ h.b →
      GradInitialInput h tests C α c₀ cPath P sStar →
    ∀ f : Config (Site R R) n → ℂ,
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      let U := initialEnergy h.b (fun q => h.Z ∅ (spinState q))
      let Rcost := fun o => initialRemoval h u₀ o f
      let loss := varL2 (torusLaw h.b R R n) f -
        varL2 (compactLaw tests h.b U) (initialTest h f)
      0 ≤ loss ∧ loss ≤ 2*removalCost tests h.b U Rcost ∧
        2*removalCost tests h.b U Rcost ≤ B*microscopicEnergy h.b f/h.b

/-- P2:L3612,L3659–3674. The initial pair weight is literally the identity.
The cost uses the real/imaginary sum before each omission supremum. -/
def GradInitialGradient.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ tests : Tests,
    (∀ s ≥ tests.ε, 0 < tests.B tests.δ s) →
    ∀ C α c₀ cPath u₀ Kvel : ℝ, 1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath →
      0 < u₀ → u₀ ≤ α/16 → 1 ≤ Kvel →
    ∀ P sStar : ℕ, ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
    ∀ h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₀ ≤ h.b →
      GradInitialInput h tests C α c₀ cPath P sStar →
    ∀ f : Config (Site R R) n → ℂ,
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      let U := initialEnergy h.b (fun q => h.Z ∅ (spinState q))
      let F := initialTest h f
      Measurable F ∧ ContDiffOn ℝ ∞ (normalizedExtension F)
        (ambientChart (chart tests.τ)) ∧
      costIntegrable tests h.b Kvel U 1 F ∧
      gradientCost tests h.b Kvel U 1 F ≤
        (1+B*Real.exp (-c*h.b))*microscopicEnergy h.b f

/-- Compatibility with the smooth core used in the spectral-gap theorem.
P2:L3497 and L6328–6330, Paper 1 L213–215. -/
def GradLocalFunReading.Stmt : Prop :=
  ∀ (R n : ℕ) [NeZero R] (F : LocalFun (Site R R) n),
    ContDiffOn ℝ ∞ (normalizedExtension F.val) (ambientChart Set.univ) ∧
    ∀ q x, complexSiteSq F.val q x = ‖F.grad q x‖^2

end
end SigmaModel


module

public import SigmaModel.Statements.Cal.Entropy
public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Cal.Failures

/-!
# u.cal.history-mgf, u.cal.entropy-forward, u.cal.forward-lipschitz
P2:L4756–4771,L4780–4813. Use one restricted selection for a separated
colour and retain its coupled output. The generic entropy estimate is
then EntropyEventCount and EntropyWindowSquare.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal Hist

noncomputable section

/-- Centered exponential moment for a sum of local history tests.
P2:L4756–4771. The bound counts each moved patch against the window
multiplicity and uses the deletion inverse. The windows have bounded diameter
(P2:L4729): the sum over the histories meeting one window runs over its sites. The threshold
b₀ on the strength is chosen before the windows, as `EntropyPinskerFor` asks; the size t₀ of
the exponent absorbs the multiplicity. -/
def CalHistoryMGF.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath α : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath → 0 < α →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ diam mult : ℕ, ∃ B t₀ : ℝ, 0 < B ∧ 0 < t₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ v ∈ d.chart,
    ∀ m : ℕ, ∀ A : Fin m → Finset (Site R R),
      (∀ a, (A a).Nonempty ∧ Hist.setDiameter (A a) ≤ diam) →
      (∀ x : Site R R, (Finset.univ.filter fun a => x ∈ A a).card ≤ mult) →
    ∀ f : Fin m → d.Collection → ℝ,
      (∀ a, localTest d (A a) (fun γ => (f a γ : ℂ)) ∧ ∀ γ, |f a γ| ≤ 1) →
    let μ := d.π ∅ v
    let F := fun γ => ∑ a, f a γ
    ∀ t : ℝ, |t| ≤ t₀ →
      Real.log (∫ γ, Real.exp (t*(F γ - ∫ η, F η ∂μ)) ∂μ) ≤ B*m*t^2

/-- The coupled restriction in a single colour of a fixed forward transition.
Correct joint law of (input, full output) and conditional product law of the
restricted windows are explicit. Every subfamily has the exponential error
bound, which is essential when relative entropy is only o(m).
P2:L4780–4793. -/
def CalRestrictedForward.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, 1 ≤ s₀ ∧
    ∀ radius ≥ s₀, ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ tr : Transition s, tr.isForward → depth tr.source ≤ k → depth tr.target ≤ k →
    letI := s.levelNeZero hs true tr.coarse
    ∀ m : ℕ, ∀ A : Fin m → Finset (s.LevelSite true tr.target),
    tr.windowsValid true A diam mult →
    let B := fun a => (A a).image (Cal.ancestor s true tr.target tr.coarse)
    (∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (B a) (3*radius))
      (Compact.neighbourhood (B b) (3*radius))) →
    let X := fun a => Config (A a) s.n
    ∃ (κ : ∀ a : Fin m, Kernel (Level s true tr.source) (X a))
      (μ : Measure ((Level s true tr.source × Level s true tr.target) × (∀ a, X a)))
      (K : Kernel (Level s true tr.source) (∀ a, X a)),
      (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
      μ.map Prod.fst = E.P.map (fun z => (tr.input E z,tr.result E z)) ∧
      μ.map (fun z => (z.1.1,z.2)) = (E.P.map (tr.input E)) ⊗ₘ K ∧
      (∀ v, K v = Measure.pi fun a => κ a v) ∧
      (∀ a v v', Set.EqOn v v' (tr.inputWindow hs true (A a) (2*radius)) →
        κ a v = κ a v') ∧
      (∀ I : Finset (Fin m), μ.real
        (⋂ a ∈ I, {z | restrictField (A a) z.1.2 ≠ z.2 a}) ≤
        Real.exp (-c*radius*I.card)) ∧
      (∀ i : Fin s.J, ∀ _h : tr = Transition.forward i,
        ∀ a (v v' : Level s true tr.source),
        v ∈ levelSupport D r.t true tr.source →
        v' ∈ levelSupport D r.t true tr.source →
        (Bg.tv (κ a v) (κ a v')).toReal ≤ Cs *
          (⨆ x : tr.inputWindow hs true (A a) (2*radius),
            ‖(v x.val : Amb s.n) - (v' x.val : Amb s.n)‖))

end
end SigmaModel

module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Hist.Prefix
public import SigmaModel.Statements.Hist.Omissions
public import SigmaModel.Statements.Prob.Sampling
public import SigmaModel.Defs.Cal.Setup

/-!
# u.cal.fail, u.cal.path, u.cal.fail-many (P2:L4617–4649,L4780–4793)
Restricted selections use the same fixed rules, priority and attempt arrays.
The joint estimate is for one restricted run per colour, as opposed to
separate full runs for each requested window.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Hist

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

def Cal.OmissionMass (d : StepData X Y (Site R R) J n) : Prop :=
  ∃ U : Set (Config X n), MeasurableSet U ∧ Prod.fst '' d.running ⊆ U ∧
    ∀ A : Finset X, d.omittedInputOn U A Set.univ ≤ 1

/-- Every stage of the chain satisfies the omission hypothesis of the failure estimates: the
input cutoff products, with any cutoffs omitted, have mass at most one on the enlarged running
domain. This is p.cpt.omit at the preceding change; at the first stage there are no spin
cutoffs. P2:L1887–1901, L4628–4630. -/
def CalOmissionMass.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Compact.Schedule) (hs : s.Valid) (D : Stiff.Chain s hs), H₀ ≤ s.H →
      r.ChainInput D →
    ∀ ref : Bool,
      (letI := s.levelNeZero hs ref (0 : Fin (s.J+1))
       letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
       letI := (D.initial ref).order
       Cal.OmissionMass (D.initial ref).data) ∧
      (∀ i : Fin s.J, letI := (D.steps ref i).order
        Cal.OmissionMass (D.steps ref i).data) ∧
      ∀ A : Cal.Appendix s ref, r.AppendInput D A → ∀ i : Fin (s.J+1),
        letI := s.levelNeZero hs ref i
        letI := (A i).order
        Cal.OmissionMass (A i).data

/-- P2:L4617–4632. The preceding omission theorem bounds the mass of
every repaired input cutoff product on the enlarged running domain.
The entire failure count estimate is for arbitrary restricted selections. -/
def CalFailureCount.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ c b₀ : ℝ, 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Cal.OmissionMass d →
    ∀ S I : Finset J, I ⊆ S →
      IsProbabilityMeasure (d.restrictedRunLaw S ∅) ∧
      MeasurableSet {z : State X Y n × d.Word | I ⊆ z.2.1.failures} ∧
      (d.restrictedRunLaw S ∅).real {z | I ⊆ z.2.1.failures} ≤
        Real.exp (-c*d.b*I.card)

/-- Independent per-label priorities and per-attempt rejection streams.
No conditional choice of a uniform sampler on the mark space is needed. -/
abbrev Cal.Seeds (d : StepData X Y (Site R R) J n) :=
  ∀ j : J, unitInterval × (ℕ → unitInterval × (ℕ → (d.rules j).Mark × unitInterval))

def Cal.seedLaw (d : StepData X Y (Site R R) J n) : Measure (Cal.Seeds d) :=
  Measure.pi fun j => (volume : Measure unitInterval).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval).prod
      (Measure.infinitePi fun _ : ℕ => (d.rules j).reference.prod volume))

abbrev Cal.Simulator (d : StepData X Y (Site R R) J n) :=
  Finset J → State X Y n × Cal.Seeds d → d.Word

def Cal.Simulator.Valid (d : StepData X Y (Site R R) J n) (G : Cal.Simulator d) : Prop :=
  ∀ S : Finset J, Measurable (G S) ∧
    (d.input.prod (Cal.seedLaw d)).map (fun z => (z.1,G S z)) = d.restrictedRunLaw S ∅ ∧
    ∀ (r r' : State X Y n) (u u' : Cal.Seeds d),
      d.Agree (S.biUnion fun j => (d.rules j).patch) r r' →
      (∀ j ∈ S, u j = u' j) → G S (r,u) = G S (r',u')

def Cal.simOutput (d : StepData X Y (Site R R) J n) (G : Cal.Simulator d)
    (S : Finset J) (r : State X Y n) (u : Cal.Seeds d) : State X Y n :=
  runState r (G S (r,u)).attempts

def Cal.selectNear (d : StepData X Y (Site R R) J n)
    (A : Finset (Site R R)) (radius : ℕ) : Finset J :=
  Finset.univ.filter fun j =>
    ((d.rules j).patch ∩ Compact.neighbourhood A radius).Nonempty

/-- The common simulator and the two-run path bound. Each input marginal
is d.input, even if the two input fields are coupled arbitrarily.
P2:L4635–4640. -/
def CalFailurePaths.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Cal.OmissionMass d →
    ∃ G : Cal.Simulator d, G.Valid d ∧
      ∀ (S T : Finset J) (A : Finset (Site R R)) (radius : ℕ),
      B*logarithmic C P d.b ≤ radius →
      (∀ j ∈ Cal.selectNear d A radius, j ∈ S ↔ j ∈ T) →
      ∀ μ : Measure (State X Y n × State X Y n), IsProbabilityMeasure μ →
        μ.map Prod.fst = d.input → μ.map Prod.snd = d.input →
      let event := {z : (State X Y n × State X Y n) × Cal.Seeds d |
        d.Agree (Compact.neighbourhood A radius) z.1.1 z.1.2 ∧
        ¬ d.Agree A (Cal.simOutput d G S z.1.1 z.2)
          (Cal.simOutput d G T z.1.2 z.2)}
      MeasurableSet event ∧
        (μ.prod (Cal.seedLaw d)).real event ≤ B*A.card*Real.exp (-c*radius)

/-- Simultaneous mismatch estimate, repair of P2:L4780.
The restricted selection is the union over the colour. For each subfamily
of windows the two-run bound retains the exponent proportional to its size. The threshold b₀
on the strength is chosen before the diameter of the windows, as `CalRestrictedForward` asks;
the diameter enters only the least radius r₀. -/
def CalFailureMany.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ diam : ℕ, ∃ r₀ : ℕ, 1 ≤ r₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Cal.OmissionMass d →
    ∃ G : Cal.Simulator d, G.Valid d ∧
      ∀ radius ≥ r₀, B*logarithmic C P d.b ≤ radius →
      ∀ (m : ℕ) (A : Fin m → Finset (Site R R)),
        (∀ a, (A a).Nonempty ∧ Hist.setDiameter (A a) ≤ diam) →
        (∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
          (Compact.neighbourhood (A b) (3*radius))) →
      let S := Finset.univ.biUnion fun a => Cal.selectNear d (A a) radius
      let event := fun a => {z : State X Y n × Cal.Seeds d |
        ¬ d.Agree (A a) (Cal.simOutput d G Finset.univ z.1 z.2)
          (Cal.simOutput d G S z.1 z.2)}
      (∀ a, MeasurableSet (event a)) ∧
      (∀ a, ∀ᵐ z ∂d.input.prod (Cal.seedLaw d),
        d.Agree (A a) (Cal.simOutput d G S z.1 z.2)
          (Cal.simOutput d G (Cal.selectNear d (A a) radius) z.1 z.2)) ∧
      ∀ I : Finset (Fin m), (d.input.prod (Cal.seedLaw d)).real (⋂ a ∈ I, event a) ≤
        Real.exp (-c*radius*I.card)

end
end SigmaModel


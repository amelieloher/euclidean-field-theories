module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Hist.Locality

/-!
# p.cal.posterior, P2:L4653–4708
Reverse tests may inspect a finer compact grid or the microscopic grid.
The starting field is quantified pointwise on the closed support.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

abbrev Cal.Target (s : Schedule) := Option (Fin (s.J+1))

def Cal.Target.level {s : Schedule} (j : Target s) : Fin (s.J+1) := j.getD 0

def Cal.Target.field {s : Schedule} {ref : Bool} (j : Target s) (z : Run s ref) :
    Level s ref j.level :=
  match j with
  | none => z.q
  | some i => z.v i

def Cal.Reference.reverseRun {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {ref : Bool} (E : Reference D ref) (app : Bool) (i : Fin (s.J+1))
    (V : Level s ref i) : Measure (Run s ref) :=
  if app then E.givenV i ∘ₘ E.appendReverse i V else E.givenV i V

def Cal.startSupport {s : Schedule} {hs : s.Valid} (D : Chain s hs) (r : Rules)
    (ref app : Bool) (i : Fin (s.J+1)) : Set (Level s ref i) :=
  if app then outputSupport s ref i r.a₂ r.cut else levelSupport D r.t ref i

def Cal.LocalTest {s : Schedule} (hs : s.Valid) (ref : Bool)
    (i : Fin (s.J+1)) (D : Finset (s.LevelSite ref i)) (j : Target s)
    (f : Level s ref j.level → ℝ) : Prop :=
  Measurable f ∧ ∀ q q', Set.EqOn q q' (descendants s hs ref j.level i D) → f q = f q'

def Cal.FourthBound {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (r : Rules) {ref : Bool} (E : Reference D ref) (app : Bool) (i : Fin (s.J+1))
    (j : Target s) (f : Level s ref j.level → ℝ) : Prop :=
  ∀ V ∈ startSupport D r ref app i,
    MemLp (f ∘ j.field) 4 (E.reverseRun app i V) ∧
    euclidLp (E.reverseRun app i V) 4 (f ∘ j.field) ≤ 1

/-- The single reverse steps: `inl none` undoes the initial cutoff, `inl (some i)` the change
from level i+1 to level i, and `inr i` the appended cutoff at level i. -/
abbrev Cal.ReverseStep (s : Schedule) := Option (Fin s.J) ⊕ Fin (s.J+1)

def Cal.ReverseStep.source {s : Schedule} : ReverseStep s → Fin (s.J+1)
  | .inl none => 0
  | .inl (some i) => i.succ
  | .inr i => i

def Cal.ReverseStep.target {s : Schedule} : ReverseStep s → Fin (s.J+1)
  | .inl none => 0
  | .inl (some i) => i.castSucc
  | .inr i => i

def Cal.ReverseStep.kernel {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
    (E : Reference D ref) : (u : ReverseStep s) →
      Kernel (Level s ref u.source) (Level s ref u.target)
  | .inl none => E.reverse.initial
  | .inl (some i) => E.reverse.steps i
  | .inr i => E.appendReverse i

/-- The inputs of one reverse step: the closed support of the source level, or of the output
of the appended cutoff. -/
def Cal.ReverseStep.support {s : Schedule} {hs : s.Valid} (D : Chain s hs) (r : Rules)
    (ref : Bool) : (u : ReverseStep s) → Set (Level s ref u.source)
  | .inl none => levelSupport D r.t ref 0
  | .inl (some i) => levelSupport D r.t ref i.succ
  | .inr i => outputSupport s ref i r.a₂ r.cut

/-- p.cal.posterior for one reverse step and tests bounded by one (P2:L4657–4699): agreement
of the two kernels on tests of the descendants of A, and covariance within one kernel. The
distances are in units of the starting grid. `CalPosteriorAgreement` and
`CalPosteriorCovariance` are its iteration P2:L4701–4707. -/
def CalPosteriorStep.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ u : ReverseStep s, letI := s.levelNeZero hs true u.source
    ∀ (A : Finset (s.LevelSite true u.source)), A.Nonempty →
    ∀ f : Level s true u.target → ℝ, Measurable f → (∀ q, |f q| ≤ 1) →
      (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source A) → f q = f q') →
    (∀ V V', V ∈ u.support D r true → V' ∈ u.support D r true →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
        |(∫ q, f q ∂u.kernel E V) - ∫ q, f q ∂u.kernel E V'| ≤
          C * (D.b u.source.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius)) ∧
    ∀ (B : Finset (s.LevelSite true u.source)), B.Nonempty →
    ∀ g : Level s true u.target → ℝ, Measurable g → (∀ q, |g q| ≤ 1) →
      (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source B) → g q = g q') →
    ∀ V ∈ u.support D r true,
      |(∫ q, f q * g q ∂u.kernel E V) -
          (∫ q, f q ∂u.kernel E V) * (∫ q, g q ∂u.kernel E V)| ≤
        C * (D.b u.source.val)^P * (1+(A.card : ℝ)+B.card)^P *
          Real.exp (-c*Hist.setDistance A B)

/-- Agreement for arbitrary supported starts and normalized fourth-moment tests.
P2:L4657–4661,L4672–4707. The distance is in units of the starting grid.
The fourth-moment form includes measurable tests bounded by one. -/
def CalPosteriorAgreement.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (app : Bool) (i : Fin (s.J+1)), letI := s.levelNeZero hs true i
    ∀ (A : Finset (s.LevelSite true i)), A.Nonempty →
    ∀ j : Target s, j.level ≤ i →
    ∀ f : Level s true j.level → ℝ,
      LocalTest hs true i A j f → FourthBound r E app i j f →
    ∀ V V', V ∈ startSupport D r true app i → V' ∈ startSupport D r true app i →
    ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
      |(∫ z, f (j.field z) ∂E.reverseRun app i V) -
        ∫ z, f (j.field z) ∂E.reverseRun app i V'| ≤
          C * (D.b i.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius)

/-- Conditional covariance after any number of reverse steps.
The tests can end at different finer grids. P2:L4662–4666,L4699–4707. -/
def CalPosteriorCovariance.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (app : Bool) (i : Fin (s.J+1)), letI := s.levelNeZero hs true i
    ∀ (A B : Finset (s.LevelSite true i)), A.Nonempty → B.Nonempty →
    ∀ j k : Target s, j.level ≤ i → k.level ≤ i →
    ∀ (f : Level s true j.level → ℝ) (g : Level s true k.level → ℝ),
      LocalTest hs true i A j f → LocalTest hs true i B k g →
      FourthBound r E app i j f → FourthBound r E app i k g →
    ∀ V ∈ startSupport D r true app i,
      let μ := E.reverseRun app i V
      |(∫ z, f (j.field z) * g (k.field z) ∂μ) -
        (∫ z, f (j.field z) ∂μ)*(∫ z, g (k.field z) ∂μ)| ≤
        C * (D.b i.val)^P * (1+(A.card : ℝ)+B.card)^P *
          Real.exp (-c*Hist.setDistance A B)

end
end SigmaModel

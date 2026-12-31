module

public import SigmaModel.Statements.Cal.EntropySteps
public import SigmaModel.Statements.Cal.Assembly

/-!
# Division of `CalRestrictedForward`, P2:L4780–4813
The window law of a restricted selection is explicit. The first statement is the coupling with
the full transition, the second the Lipschitz dependence of the explicit law on its input.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal Hist

noncomputable section

section Law

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- The law of the new observations given the incoming field: the density of the input at fixed
q, without the cutoffs of q, which do not depend on the observations (`RuleProperties.fineCutoff`).
P2:L4782. -/
def Cal.noiseLaw (d : StepData X Y (Site R R) J n) (q : Config X n) : Measure (Config Y n) := by
  classical
  exact normalize ((productUnif Y n).withDensity fun V => ENNReal.ofReal
    (if (q,V) ∈ d.chart then
      Real.exp (-d.b*d.energy (q,V)) * ∏ y, d.cutoff (Sum.inr y) (q,V) else 0))

/-- The law of the word of the selection S from a fixed state; `StepData.restrictedRunLaw`
is its average over the input. -/
def Cal.wordLaw (d : StepData X Y (Site R R) J n) (S : Finset J) (r : State X Y n) :
    Measure d.Word :=
  (wordReference.restrict {g : d.Word | g.Valid ∧ g.1.1 = S}).withDensity
    fun g => ENNReal.ofReal (d.forwardDensity ∅ r g)

/-- The law of the output of the selection S given the incoming field. -/
def Cal.selectedOutput (d : StepData X Y (Site R R) J n) (S : Finset J) (q : Config X n) :
    Measure (State X Y n) :=
  (Cal.noiseLaw d q).bind fun V =>
    (Cal.wordLaw d S (q,V)).map fun g => runState (q,V) g.attempts

end Law

/-- The law of the output on the window A when only the labels near A are run. For the reverse
directions the value is zero. P2:L4783–4786. -/
def Cal.windowLaw {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
    (E : Reference D ref) (radius : ℕ) :
    (tr : Transition s) → (A : Finset (s.LevelSite ref tr.target)) →
      Level s ref tr.source → Measure (Config A s.n)
  | .forward i, A, v =>
      letI := (D.steps ref i).order
      let d := (D.steps ref i).data
      (Cal.selectedOutput d (Cal.selectNear d A radius) v).map fun r => restrictField A r.2
  | .append i false, A, v =>
      letI := s.levelNeZero hs ref i
      letI := (E.appended i).order
      let d := (E.appended i).data
      (Cal.selectedOutput d (Cal.selectNear d A radius) v).map fun r => restrictField A r.1
  | .terminal false, A, v =>
      letI := s.levelNeZero hs ref (Fin.last s.J)
      letI := (D.terminal ref).order
      let d := (D.terminal ref).data
      (Cal.selectedOutput d (Cal.selectNear d A radius) v).map fun r => restrictField A r.1
  | .backward _, _, _ => 0
  | .append _ true, _, _ => 0
  | .terminal true, _, _ => 0

/-- The coupling of `CalRestrictedForward`: one restricted run for the union of the selections,
which splits into independent runs given the input. The law of each window is the explicit one on
the support of the input. The inputs are `CalFailureMany`, `CalOmissionMass` and the forward
equations of the reference. P2:L4780–4793. -/
def CalRestrictedCoupling.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, 1 ≤ s₀ ∧
    ∀ radius ≥ s₀,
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
      ∀ a, ∀ v ∈ levelSupport D r.t true tr.source, κ a v = Cal.windowLaw E radius tr (A a) v

/-- u.cal.forward-lipschitz: at a fixed depth the explicit window law of a noisy forward step is
Lipschitz in the input on the enlarged window. The constant depends on H, the depth, the diameter
and the radius. P2:L4803–4813. -/
def CalRestrictedLipschitz.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam : ℕ,
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ radius ≥ s₀, ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ i : Fin s.J, depth i.castSucc ≤ k →
    ∀ A : Finset (s.LevelSite true i.succ), A.Nonempty →
      Hist.setDiameter (A.image (Cal.ancestor s true i.succ (Fin.last s.J))) ≤ diam →
    ∀ v ∈ levelSupport D r.t true i.castSucc, ∀ v' ∈ levelSupport D r.t true i.castSucc,
      (Bg.tv (Cal.windowLaw E radius (.forward i) A v)
        (Cal.windowLaw E radius (.forward i) A v')).toReal ≤ Cs *
        (⨆ x : (Transition.forward i).inputWindow hs true A (2*radius),
          ‖(v x.val : Amb s.n) - (v' x.val : Amb s.n)‖)

/-- P2:L4780–4813. -/
theorem calRestrictedForward_of (coupling : CalRestrictedCoupling.Stmt)
    (lip : CalRestrictedLipschitz.Stmt) : CalRestrictedForward.Stmt := by
  unfold CalRestrictedCoupling.Stmt at coupling
  unfold CalRestrictedLipschitz.Stmt at lip
  unfold CalRestrictedForward.Stmt
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and coupling lip)
  rintro r - ⟨⟨H₁, hH₁, coupling⟩, H₂, -, lip⟩
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), fun H hH k diam mult => ?_⟩
  obtain ⟨c, hc, s₁, hs₁, coupling⟩ := coupling H ((le_max_left _ _).trans hH) k diam mult
  obtain ⟨s₂, -, lip⟩ := lip H ((le_max_right _ _).trans hH) k diam
  refine ⟨c, hc, max s₁ s₂, hs₁.trans (le_max_left _ _), fun radius hrad => ?_⟩
  obtain ⟨Cs, hCs, lip⟩ := lip radius ((le_max_right _ _).trans hrad)
  refine ⟨Cs, hCs, fun s hs D hHs E hE tr htr hsource htarget m A hA hdisj => ?_⟩
  obtain ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    coupling radius ((le_max_left _ _).trans hrad) s hs D hHs E hE tr htr hsource htarget m A
      hA hdisj
  refine ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  rintro i rfl a v v' hv hv'
  rw [h9 a v hv, h9 a v' hv']
  exact lip s hs D hHs E hE i hsource (A a) (hA.1 a).1 (hA.1 a).2 v hv v' hv'

end
end SigmaModel

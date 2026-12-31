module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# p.cpt.history (P2:L1804–1815, L1818–1878)

Termination and recovery, finite positive partition integrals, and the
joint change of variables are separate proof obligations.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ContDiff

namespace SigmaModel

/-- u.hist.termination, P2:L1781, L1823–1833, L1883.
The finite word law is the experiment, including imposed successes. -/
def HistoryRunLaw.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ F : Finset (J × ℕ),
      IsProbabilityMeasure (d.runLaw F) ∧
      (∀ᵐ z ∂d.runLaw F, z.1 ∈ d.inputSupport ∧ z.2.Valid ∧
        z.2.1.1 = Finset.univ ∧ SupportedWord z.1 z.2.attempts) ∧
      (d.runLaw F).map Prod.fst = d.input ∧
      Measurable (fun z : State X Y n × d.Word => z.2.finish z.1) ∧
      (∀ᵐ z ∂d.runLaw F, Collection.Valid d.cap z.2.collection ∧
        Collection.undo z.2.collection (runState z.1 z.2.attempts) = z.1)

/-- u.hist.interleave, P2:L1835–1839. The compatibility graph concerns label
neighbourhoods. The full field can be recovered in either order. -/
def HistoryInterleaving.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ g : d.Word, g.Valid → g.1.1 = Finset.univ →
      (∀ j h, g.collection j = Sum.inr h → h.Valid) ∧
      ∀ r, Collection.undo g.collection (runState r g.attempts) = r

/-- u.hist.inverse-support, P2:L1847–1857, L1878.
Use closed supports for distinguished differentiated factors at zeros. -/
def HistoryInverseSupport.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    (∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) →
      Collection.undo γ r ∈ d.chart ∧
      ∀ g : d.Word, g.IsHistory d.cap → r ∈ d.closedSupport g →
        (∀ h ∈ memberList γ, g.compatible h) →
        Collection.undo (Collection.insert γ g) r ∈ d.chart ∧
        c₀ * g.1.count ≤
          d.energy (Collection.undo (Collection.insert γ g) r) -
          d.energy (Collection.undo γ r)) ∧
    (∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
      ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧
        ∀ r ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
          (∀ g ∈ memberList γ, r ∈ d.closedSupport g) →
          Collection.undo γ r ∈ K') ∧
    ∀ r ∈ d.output, ∀ γ : d.Collection, d.active ∅ r γ →
      Collection.undo γ r ∈ d.inputSupport

/-- u.hist.normalizer, P2:L1789–1798, L1876–1878.
The reference is finite; the empty atom has weight one even with exclusions. -/
def HistoryNormalisation.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ E : Set d.Word, MeasurableSet E →
      IsFiniteMeasure (d.weights E).reference ∧
      (d.weights E).reference {empty} = 1 ∧
      Measurable (Function.uncurry (d.weights E).weight) ∧
      Measurable (Function.uncurry (d.weights E).undo) ∧
      (∀ r ∈ d.chart, ∀ γ, 0 ≤ d.weight E r γ) ∧
      ∀ r ∈ d.chart, Integrable (d.weight E r) (d.weights E).reference ∧
        1 ≤ d.Z E r ∧ IsProbabilityMeasure (d.π E r) ∧
        (∀ᵐ γ ∂d.π E r, d.active E r γ)

/-- p.cpt.history/joint, P2:L1804–1808, L1839–1864.
The actual reference law of marked runs pushes forward to the displayed density. -/
def HistoryJointLaw.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    (d.runLaw ∅).map (fun z => z.2.finish z.1) = d.jointLaw ∧
    (∀ᵐ z ∂d.jointLaw, z.1 ∈ d.output ∧ d.active ∅ z.1 z.2) ∧
    d.jointLaw.map (fun z => Collection.undo z.2 z.1) = d.input ∧
    d.jointLaw = (d.jointLaw.map Prod.fst).bind (d.weights ∅).joint

/-- p.cpt.history/smooth, P2:L1815, L1878.
The all-order fixed-volume domination is in RuleSmooth. Tests need only be
smooth near the input support; the reconstructed spin lies there. -/
def HistoryPartitionSmooth.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    (∀ E : Set d.Word, MeasurableSet E →
      SmoothOn (d.Z E) d.chart ∧
      ∀ γ : d.Collection, SmoothOn (fun r => d.weight E r γ) d.chart) ∧
    ∀ (f : Config X n → ℝ) (U : Set (Config X n)),
      Measurable f → IsOpen U → Prod.fst '' d.inputSupport ⊆ U →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart U) →
      SmoothOn (fun r => ∫ γ, f ((d.weights ∅).undo r γ) ∂d.π ∅ r) d.output


/-- P2:L1857, L3827. Active collections on the output domain reconstruct
a supported full run even if last successes have to be imposed. -/
def HistorySupportedReconstruction.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ r ∈ d.output, ∀ γ : d.Collection, d.active ∅ r γ →
      (∀ x : Site R R, (∑ g ∈ members γ, match γ g with
        | Sum.inl _ => 0
        | Sum.inr h => (h.attempts.filter fun a =>
            a.2.isSome && x ∈ (d.rules a.1).moving).length : ℕ) ≤ C) ∧
      ∃ g : d.Word, g.Valid ∧ g.1.1 = Finset.univ ∧
        g.collection = γ ∧ SupportedWord (Collection.undo γ r) g.attempts ∧
        runState (Collection.undo γ r) g.attempts = r


/-- Restricted selections are full words with the other labels compelled to
succeed, then erased (P2:L1781, L4622–4628). Extra draws do not change the
per-label attempt indices of retained labels. -/
def HistoryRestrictedRun.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ S : Finset J, ∀ F : Finset (J × ℕ),
      IsProbabilityMeasure (d.restrictedRunLaw S F) ∧
      (d.restrictedRunLaw S F).map Prod.fst = d.input ∧
      (d.runLaw (F ∪ d.forceOutside S)).map (fun z => (z.1, z.2.restrict S)) =
        d.restrictedRunLaw S F

end SigmaModel



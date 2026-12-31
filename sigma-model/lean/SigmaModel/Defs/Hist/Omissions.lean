module

public import SigmaModel.Defs.Hist.Prefix

/-!
# x.hist.omit (P2:L1883–1890, L1903–1914)

Last successes may be imposed even when the corresponding probability is
zero. The omitted density is a product with the designated factors removed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Hist

noncomputable section

open Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

def StepData.lastReached (F : Finset (J × ℕ)) (g : d.Word) : Prop :=
  ∀ a ∈ F, ∃ i : Fin g.1.2.1.val,
    d.index g i = a ∧ d.last g i ∧ (g.attempt i).2.isNone

def StepData.omittedJoint (L : Finset J) (E : Set (State X Y n)) :
    Measure (State X Y n × d.Collection) := by
  classical
  exact (d.area.prod (d.weights ∅).reference).withDensity fun z =>
    ENNReal.ofReal (if z.1 ∈ d.output ∩ E then
      Real.exp (-d.b * d.energy z.1) * d.weight ∅ z.1 z.2 *
        (∏ j ∈ Finset.univ \ L, (d.rules j).pass z.1) / (∫ r, d.inWeight r ∂d.area)
    else 0)

def forcedIndices {L : Finset J} {K : ℕ} (a : L → Fin K) : Finset (J × ℕ) :=
  Finset.univ.image fun j : L => (j.val, (a j).val + 1)

def StepData.forcedJoint (F : Finset (J × ℕ)) (E : Set (State X Y n)) :
    Measure (State X Y n × d.Collection) :=
  ((d.runLaw F).restrict {z | d.lastReached F z.2 ∧ (z.2.finish z.1).1 ∈ d.output ∩ E})
    |>.map (fun z => z.2.finish z.1)

def StepData.restoredFine (μ : Measure (State X Y n × d.Collection)) :
    Measure (Config X n) :=
  μ.map (fun z => (Collection.undo z.2 z.1).1)

/-- The two bounds of p.cpt.omit for a marked law `ν` with `m` omitted tests, with
equality at the empty omission (P2:L1893–1901), in the form for `i < J`: the first stage and the
observations. The last step has a different factor, stated in `HistoryFinalOmission`. -/
def OmissionBounds (ν : Measure (State X Y n × d.Collection)) (μ : Measure (Config X n))
    (c : ℝ) (m : ℕ) : Prop :=
  (∀ G : State X Y n × d.Collection → ℝ≥0∞, Measurable G →
    (∫⁻ z, G z ∂ν) ≤ ENNReal.ofReal (Real.exp (-c * d.b * m)) *
      ⨆ F : Finset (J × ℕ), ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw F) ∧
  d.restoredFine ν ≤ ENNReal.ofReal (Real.exp (-c * d.b * m)) • μ ∧
  (m = 0 → ν = (d.runLaw ∅).map (fun z => z.2.finish z.1) ∧ d.restoredFine ν = μ)

end
end SigmaModel.Hist

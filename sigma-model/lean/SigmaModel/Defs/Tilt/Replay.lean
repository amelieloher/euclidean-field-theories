module

public import SigmaModel.Defs.Tilt.Failures
public import SigmaModel.Defs.Tilt.Gain

/-!
# x.tilt.margins, u.tilt.component, P2:L5668–5693
A single forward draw retains the initial observation and the full marked
word. The margin array is a finite array indexed by deterministic label sets.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]

abbrev Draw (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) :=
  Config g.Y n × d.Word

def forwardDraw (d : Hist.StepData g.X g.Y g.Y g.TestLabel n)
    (φ : ℝ → ℝ) (t : Tests) (v : Config g.X n) : Measure (Draw d) :=
  ((g.noiseLaw φ t d.b v).prod
    (Hist.wordReference.restrict {h : d.Word | h.Valid ∧ h.1.1 = Finset.univ})).withDensity
      fun z => ENNReal.ofReal (d.forwardDensity ∅ (v,z.1) z.2)

abbrev PairedDraw (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) :=
  (Draw d × Draw d) × (Finset g.TestLabel → ℝ≥0∞)

def drawFailures (d : Hist.StepData g.X g.Y g.Y g.TestLabel n)
    (z : PairedDraw d) : Finset g.TestLabel :=
  z.1.1.2.1.failures ∪ z.1.2.2.1.failures

def componentPatch (d : Hist.StepData g.X g.Y g.Y g.TestLabel n)
    (A : Finset g.TestLabel) : Finset g.Y :=
  (Hist.neighbourhood d.rules A).biUnion fun j => (d.rules j).patch

def componentChildren (d : Hist.StepData g.X g.Y g.Y g.TestLabel n)
    (A : Finset g.TestLabel) : Finset g.X :=
  Finset.univ.filter fun x => g.index x ∈ componentPatch d A

def connectedTouching (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) (y : g.Y) :
    Finset (Finset g.TestLabel) := by
  classical
  exact Finset.univ.filter fun A =>
    Hist.connected d.rules A ∧ ∃ j ∈ A, y ∈ (d.rules j).patch

end
end SigmaModel.Tilt

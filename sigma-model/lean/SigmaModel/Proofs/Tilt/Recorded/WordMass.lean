module

public import SigmaModel.Defs.Tilt.Shared
public import SigmaModel.Defs.Hist.Hypotheses
import SigmaModel.Proofs.Tilt.OutcomeSampler.Main
import SigmaModel.Proofs.Tilt.SharedLaw.Proof

/-!
# The law of a full word has mass one at every supported input (P2:L1781–1833, L5675)

`HistoryRunLaw` gives the total mass of `wordDraw d r` for almost every input `r` only. The shared
run of `TiltSharedLaw`, with the samplers of `TiltOutcomeSampler`, has this law at every `r` of the
input support, so the mass is one there. Used for `TiltRecordedReference`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel.TiltRecordedReference

theorem isProbability_wordDraw {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : Hist.StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ} (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hd : Hist.RuleProperties d C P c₀ cPath) (hs : Hist.RuleSmooth d C P)
    {r : Hist.State X Y n} (hr : r ∈ d.inputSupport) : IsProbabilityMeasure (wordDraw d r) := by
  have hC := hd.positive.1
  have h := fun j : J => TiltOutcomeSampler.proof X Y (Site R R) n d.block d.obsBlock
    (d.rules j) C hC (hd.normalized j) (fun r mark => hd.failBound j r mark)
  choose Ω mΩ ν out differ hsam using h
  have hν : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hsam j).prob
  obtain ⟨W, hW, hlaw⟩ := TiltSharedLaw.proof n hn C P c₀ cPath hC hd.positive.2.2.1
    hd.positive.2.2.2 R hR X Y J d hd hs Ω ν out differ 2 hsam
  rw [← (hlaw r hr).2]
  have : IsProbabilityMeasure (Hist.priorityReference) := by
    constructor
    simp [Hist.priorityReference]
  have : IsProbabilityMeasure (seedLaw ν d.budget) := by
    unfold seedLaw
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (hW.comp measurable_prodMk_left).aemeasurable).mpr inferInstance

end SigmaModel.TiltRecordedReference

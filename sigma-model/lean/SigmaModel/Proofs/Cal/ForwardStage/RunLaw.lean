module

public import SigmaModel.Statements.Cal.Failures
public import SigmaModel.Proofs.Hist.JointLaw.Main

/-!
# Joint law of a forward stage, P2:L4633–4640, L4646
The input and endpoint of the full simulator have the joint law obtained by recovering
the input from the final state and its collection of histories.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.CalForwardStage

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

theorem simulator_jointLaw (hn : 3 ≤ n) (hR : 3 ≤ R)
    (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {G : Cal.Simulator d} (hG : G.Valid d) :
    (d.input.prod (Cal.seedLaw d)).map (fun z => (z.1.1, Cal.simOutput d G Finset.univ z.1 z.2)) =
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, z.1)) := by
  have hrun := HistoryRunLaw.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
    h.positive.2.2.2 R hR X Y J d h hs ∅
  have hjoint := HistoryJointLaw.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
    h.positive.2.2.2 R hR X Y J d h hs
  have hnormal := HistoryNormalisation.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
    h.positive.2.2.2 R hR X Y J d h hs ∅ MeasurableSet.empty
  have hfinish := hrun.2.2.2.1
  have hundo : Measurable (fun z : State X Y n × d.Collection =>
      ((d.weights ∅).undo z.1 z.2, z.1)) :=
    hnormal.2.2.2.1.prodMk measurable_fst
  have hword : Measurable (fun z : State X Y n × d.Word =>
      (z.1.1, runState z.1 z.2.attempts)) := measurable_fst.fst.prodMk hfinish.fst
  have hpair := measurable_fst.prodMk (hG Finset.univ).1
  calc
    _ = (d.runLaw ∅).map (fun z => (z.1.1, runState z.1 z.2.attempts)) := by
      rw [Hist.StepData.runLaw, ← (hG Finset.univ).2.1, Measure.map_map hword hpair]
      rfl
    _ = _ := by
      rw [← hjoint.1, Measure.map_map hundo hfinish]
      apply Measure.map_congr
      filter_upwards [hrun.2.2.2.2] with z hz
      change (z.1.1, runState z.1 z.2.attempts) =
        ((Collection.undo z.2.collection (runState z.1 z.2.attempts)).1,
          runState z.1 z.2.attempts)
      rw [hz.2]

end SigmaModel.CalForwardStage


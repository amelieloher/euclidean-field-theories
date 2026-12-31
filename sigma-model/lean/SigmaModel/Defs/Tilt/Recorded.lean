module

public import SigmaModel.Defs.Tilt.Failures
public import SigmaModel.Defs.Tilt.Replay
public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Defs.Cal.Averages
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# x.tilt.paired, l.tilt.fail (P2:L5534–5538, L5540–5549, L5556–5573)
The reference experiment with its histories, and the recorded form of `U_i`.

Indices are those of `Cal`: forward `i` is the paper's reversed level `J-i`. The step `l : Fin s.J`
goes from the fine level `l.castSucc` to the coarse level `l.succ`, at strength `D.b l`. The fresh
observations of the runs from level `i` are the steps with `i ≤ l.castSucc`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.Tilt

noncomputable section

variable {s : Schedule} {hs : s.Valid}

/-- `P` is the reference experiment of `Cal` together with its histories (P2:L5534–5538,
L5554–5563): the posterior law of every record given all coarser spins and records is the reverse
joint law, and the law of every record given all finer spins and records is the forward draw.
The joint law of the records and the vertex arrays of the run is not fixed. -/
def IsRecorded (r : Cal.Rules) {D : Chain s hs} (E : Cal.Reference D true)
    (P : Measure (RecordedRun D)) : Prop :=
  IsProbabilityMeasure P ∧ P.map Prod.fst = E.P ∧
  ∀ i : Fin s.J,
    let g := s.grid hs true i
    letI := (D.steps true i).order
    let d := (D.steps true i).data
    ∃ K : Kernel (Cal.Level s true i.succ) (Record D i),
      IsMarkovKernel K ∧
      (∀ V ∈ Cal.levelSupport D r.t true i.succ,
        K V = g.reverseJoint r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
          ((D.laws true).centres i) (d.weights ∅) V) ∧
      (∀ᵐ z ∂P, (z.2 i).1.2 = z.1.v i.succ ∧
        (d.weights ∅).undo (z.2 i).1 (z.2 i).2 = z.1.v i.castSucc) ∧
      (∃ hm : Measurable (coarseInput D i),
        P.map (fun z => (coarserRead D i z,z.2 i)) =
          (P.map (coarserRead D i)) ⊗ₘ K.comap (coarseInput D i) hm) ∧
      ∃ Q : Kernel (Cal.Level s true i.castSucc) (Record D i),
        IsMarkovKernel Q ∧
        (∀ v ∈ Cal.levelSupport D r.t true i.castSucc,
          Q v = (forwardDraw d r.φ r.t v).map (fun z => z.2.finish (v,z.1))) ∧
        ∃ hm : Measurable (fineInput D i),
          P.map (fun z => (finerRead D i z,z.2 i)) =
            (P.map (finerRead D i)) ⊗ₘ Q.comap (fineInput D i) hm

/-- The records of the fresh observations of a run from level `i`. -/
abbrev RecordsFrom (D : Chain s hs) (i : Fin (s.J+1)) :=
  (l : {l : Fin s.J // i ≤ l.castSucc}) → Record D l.val

def recordsFrom (D : Chain s hs) (i : Fin (s.J+1)) (z : RecordedRun D) : RecordsFrom D i :=
  fun l => z.2 l.val

/-- The test labels which fail at least once in the record of one step. -/
def recordFailures (D : Chain s hs) (l : Fin s.J) (y : Record D l) :
    Finset (s.grid hs true l).TestLabel :=
  letI := (D.steps true l).order
  failedLabels (D.steps true l).data y.2

/-- The run `U_i` with its records (P2:L4712–4719, L5534–5538): the weight of the recorded
reference run is changed through its level-`i` spins only. -/
def recordedLift {D : Chain s hs} (E : Cal.Reference D true) (P : Measure (RecordedRun D))
    (i : Fin (s.J+1)) (T : Measure (Cal.Run s true)) : Measure (RecordedRun D) :=
  P.withDensity fun z =>
    ((E.T0 T).map (Cal.Run.v i)).rnDeriv (E.P.map (Cal.Run.v i)) (z.1.v i)

/-- The history bounds of the incoming energies at every observation step of the reference
chain (P2:L1968–1980). -/
def StepsIncoming (D : Chain s hs) (C : ℝ) (P : ℕ) (rate : ℝ) (sStar : ℕ) : Prop :=
  ∀ i : Fin s.J, letI := (D.steps true i).order
    Hist.Incoming (D.steps true i).data C P rate sStar

end

end SigmaModel.Tilt

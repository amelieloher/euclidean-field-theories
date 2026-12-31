module

public import SigmaModel.Defs.Cal.Reference
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# x.tilt.paired, u.tilt.patchfail, P2:L5534–5538,L5543–5548,L5582–5587.
Use the actual marked records. Failure events are projections of the collections,
so knowing only spin marginals cannot prescribe their probabilities.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.Tilt

noncomputable section

def failedLabels {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B] [Fintype J] [LinearOrder J]
    {n : ℕ} (d : Hist.StepData X Y B J n) (γ : d.Collection) : Finset J :=
  (Hist.members γ).biUnion fun j =>
    match γ j with
    | .inl _ => ∅
    | .inr g => g.1.failures

/-- The union of the patches of the failed labels of one collection. The event `E_l(y)` of
P2:L5584 is that `y` lies in this union for one of the two runs. Not used by a statement. -/
def failurePatch {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B] [Fintype J] [LinearOrder J]
    {n : ℕ} (d : Hist.StepData X Y B J n) (γ : d.Collection) : Finset B :=
  (failedLabels d γ).biUnion fun j => (d.rules j).patch

variable {s : Schedule} {hs : s.Valid}

abbrev Record (D : Chain s hs) (i : Fin s.J) :=
  letI := (D.steps true i).order
  Hist.State (s.grid hs true i).X (s.grid hs true i).Y s.n ×
    (D.steps true i).data.Collection

abbrev Records (D : Chain s hs) := (i : Fin s.J) → Record D i

abbrev RecordedRun (D : Chain s hs) := Cal.Run s true × Records D

def runFailures (D : Chain s hs) (i : Fin s.J) (z : RecordedRun D) :
    Finset (s.grid hs true i).TestLabel :=
  letI := (D.steps true i).order
  failedLabels (D.steps true i).data (z.2 i).2

def prescribed (D : Chain s hs)
    (T : ∀ i : Fin s.J, Finset (s.grid hs true i).TestLabel) :
    Set (RecordedRun D) :=
  {z | ∀ i, T i ⊆ runFailures D i z}

/-- The event that at every step the prescribed labels fail in at least one of the two runs.
P2:L5543–5546. Not used by a statement: `TiltFailRuns` writes its event with `recordFailures`. -/
def pairedPrescribed (D : Chain s hs)
    (T : ∀ i : Fin s.J, Finset (s.grid hs true i).TestLabel) :
    Set (RecordedRun D × RecordedRun D) :=
  {z | ∀ i, T i ⊆ runFailures D i z.1 ∪ runFailures D i z.2}

abbrev Coarser (D : Chain s hs) (i : Fin s.J) :=
  ((k : {k : Fin (s.J+1) // i.succ ≤ k}) → Cal.Level s true k.val) ×
  ((k : {k : Fin s.J // i < k}) → Record D k.val)

def coarserRead (D : Chain s hs) (i : Fin s.J) (z : RecordedRun D) : Coarser D i :=
  (fun k => z.1.v k.val, fun k => z.2 k.val)

def coarseInput (D : Chain s hs) (i : Fin s.J) (z : Coarser D i) :
    Cal.Level s true i.succ :=
  z.1 ⟨i.succ, le_rfl⟩

abbrev Finer (D : Chain s hs) (i : Fin s.J) :=
  Cal.Prefix s true i.castSucc × ((k : {k : Fin s.J // k < i}) → Record D k.val)

def finerRead (D : Chain s hs) (i : Fin s.J) (z : RecordedRun D) : Finer D i :=
  (z.1.prefix i.castSucc, fun k => z.2 k.val)

def fineInput (D : Chain s hs) (i : Fin s.J) (z : Finer D i) :
    Cal.Level s true i.castSucc :=
  z.1.2 ⟨i.castSucc, le_rfl⟩

end
end SigmaModel.Tilt

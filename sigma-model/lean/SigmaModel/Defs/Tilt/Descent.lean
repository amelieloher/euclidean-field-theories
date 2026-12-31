module

public import SigmaModel.Defs.Tilt.Paths
public import SigmaModel.Defs.Tilt.Recorded
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# u.tilt.pathsum (P2:L5615–5621, L5713–5752): the two runs of a descent, and paths
The fields and the records of each run of a coupled descent, and the paths of blocks which are
summed at the end of the proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

variable {s : Schedule} {hs : s.Valid}

/-- The levels and the steps between `lo` and `hi`. -/
abbrev LevelsIn (s : Schedule) (lo hi : Fin (s.J+1)) := {l : Fin (s.J+1) // lo ≤ l ∧ l ≤ hi}

abbrev StepsIn (s : Schedule) (lo hi : Fin (s.J+1)) :=
  {l : Fin s.J // lo ≤ l.castSucc ∧ l.succ ≤ hi}

/-- The fields and the records of a run between two levels. -/
abbrev RunPart (D : Chain s hs) (lo hi : Fin (s.J+1)) :=
  ((l : LevelsIn s lo hi) → Cal.Level s true l.val) × ((l : StepsIn s lo hi) → Record D l.val)

def runPart (D : Chain s hs) (lo hi : Fin (s.J+1)) (z : RecordedRun D) : RunPart D lo hi :=
  (fun l => z.1.v l.val, fun l => z.2 l.val)

/-- The record of a forward draw. -/
def drawRecord (D : Chain s hs) (l : Fin s.J) (v : Config (s.grid hs true l).X s.n)
    (z : letI := (D.steps true l).order; Draw (D.steps true l).data) : Record D l :=
  letI := (D.steps true l).order
  z.2.finish (v,z.1)

/-- The first and the second run of a descent, with their records. -/
def firstPart (D : Chain s hs) (lo hi : Fin (s.J+1)) (ω : DescentSample D) : RunPart D lo hi :=
  (fun l => (ω.1 l.val).1, fun l => drawRecord D l.val (ω.1 l.val.castSucc).1 (ω.2 l.val).1.1)

def secondPart (D : Chain s hs) (lo hi : Fin (s.J+1)) (ω : DescentSample D) : RunPart D lo hi :=
  (fun l => (ω.1 l.val).2, fun l => drawRecord D l.val (ω.1 l.val.castSucc).2 (ω.2 l.val).1.2)

end
end SigmaModel.Tilt

module

public import SigmaModel.Defs.Tilt.Descent
public import SigmaModel.Statements.Tilt.Paths
public import SigmaModel.Statements.Tilt.Recorded

/-!
# u.tilt.pathsum (P2:L5615–5621): the laws of the two runs of a descent
Each run of a coupled descent is a run of the reference experiment with its records, started
at the fine level from its own law. `TiltDescentMarginal`
follows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- A descent of replay kernels which starts from a coupling of the level `lo` laws of `U_k`
and of the reference: from `lo` to `hi` the fields and the records of the first run have the
law of the recorded lift of `U_k`, and those of the second run have the law of the recorded
reference. Given everything finer, each record is a forward draw in both experiments, and the
weight of the lift is read from level `k ≤ lo`. -/
def TiltDescentRuns.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Cal.Reference D true), E.Valid r →
  ∀ P : Measure (RecordedRun D), IsRecorded r E P →
  ∀ (C : ℝ) (P' : ℕ) (Cs : ℝ → ℝ)
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)),
    (∀ l, IsReplayKernel r D l C P' Cs (κ l)) →
  ∀ k lo hi : Fin (s.J+1), k ≤ lo → lo ≤ hi →
    Measurable (runPart D lo hi) ∧ Measurable (firstPart D lo hi) ∧
      Measurable (secondPart D lo hi) ∧
  ∀ (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T], T ≪ E.P →
  ∀ π : Measure (FieldPair s lo),
    Bg.IsCoupling ((E.Uk k T).map (Cal.Run.v lo)) (E.P.map (Cal.Run.v lo)) π →
  ∀ Q : Measure (DescentSample D), IsDescent D lo hi κ π Q →
    Q.map (firstPart D lo hi) = (recordedLift E P k T).map (runPart D lo hi) ∧
    Q.map (secondPart D lo hi) = P.map (runPart D lo hi)

end SigmaModel

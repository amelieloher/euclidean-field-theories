module

public import SigmaModel.Defs.Tilt.Reference
public import SigmaModel.Defs.Tilt.Recorded
public import SigmaModel.Statements.Cal.Reference

/-!
# x.tilt.paired, u.tilt.multifail, P2:L5534–5538,L5554–5563
The reference experiment of Cal retains spins and vertices. The following
extension retains the original histories as well. The reverse conditional
law is specified given the ENTIRE coarser part of the run.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel

/-- The reference augmentation, with the same posterior law for every
recorded transition as HistoryObservationKernel. The projection back to
the Cal experiment preserves its complete law. -/
def TiltRecordedReference.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
  ∀ E : Cal.Reference D true, E.Valid r →
  ∃ P : Measure (RecordedRun D), IsRecorded r E P

end SigmaModel

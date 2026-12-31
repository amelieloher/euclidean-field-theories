module

public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.PrescribedEndsPartI
import KPZ.Proofs.Closed.PrescribedEndsPartII
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Closed.SampledIntervalPartII
import KPZ.Proofs.Sec09a.Attachment

/-!
# `KPZ.shortAttachment`

The conditional proof `KPZ.shortAttachment_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.ShortAttachment.Stmt`, without hypotheses. -/
theorem KPZ.shortAttachment : KPZ.ShortAttachment.Stmt :=
  KPZ.shortAttachment_of
    KPZ.sampledInterval_partII
    KPZ.prescribedEnds_partI
    KPZ.prescribedEnds_partII
    KPZ.deficit_bounds
    KPZ.roughBounds

end

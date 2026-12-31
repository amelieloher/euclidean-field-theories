module

public import KPZ.Statements.Foundations.DisjointOccurrence
import KPZ.Proofs.Foundations.DisjointOccurrence.Cube
import KPZ.Proofs.Foundations.DisjointOccurrence.Events

/-!
# `KPZ.Foundations.disjointEventsSquare`

The conditional proof `KPZ.Foundations.disjointEventsSquare_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.DisjointEventsSquare.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.disjointEventsSquare : KPZ.Foundations.DisjointEventsSquare.Stmt :=
  KPZ.Foundations.disjointEventsSquare_of
    KPZ.Foundations.reimerCube

end

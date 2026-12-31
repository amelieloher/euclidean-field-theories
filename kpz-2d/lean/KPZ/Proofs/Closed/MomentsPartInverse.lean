module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec08.InverseMoments
import KPZ.Proofs.Sec08.TailsMax

/-!
# `KPZ.moments_partInverse`

The conditional proof `KPZ.moments_partInverse_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Moments.partInverse.Stmt`, without hypotheses. -/
theorem KPZ.moments_partInverse : KPZ.Moments.partInverse.Stmt :=
  KPZ.moments_partInverse_of
    KPZ.concavityTails_partMax

end

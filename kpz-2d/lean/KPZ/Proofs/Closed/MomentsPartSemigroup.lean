module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Foundations.FormBound
import KPZ.Proofs.Sec08.MomentKernels.Semigroup
import KPZ.Proofs.Sec08.Resolvent

/-!
# `KPZ.moments_partSemigroup`

The conditional proof `KPZ.moments_partSemigroup_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Moments.partSemigroup.Stmt`, without hypotheses. -/
theorem KPZ.moments_partSemigroup : KPZ.Moments.partSemigroup.Stmt :=
  KPZ.moments_partSemigroup_of
    KPZ.resolventMargin
    KPZ.Foundations.feynmanKacFormBound

end

module

public import KPZ.Statements.Sec09b.Local
import KPZ.Proofs.Closed.IntervalEffectBound
import KPZ.Proofs.Closed.IntervalEffectLocal
import KPZ.Proofs.Sec09b.Decorrelation

/-!
# `KPZ.abruptTranslationDecorrelates`

The conditional proof `KPZ.abruptTranslationDecorrelates_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.AbruptTranslationDecorrelates.Stmt`, without hypotheses. -/
theorem KPZ.abruptTranslationDecorrelates : KPZ.AbruptTranslationDecorrelates.Stmt :=
  KPZ.abruptTranslationDecorrelates_of
    KPZ.intervalEffectLocal
    KPZ.intervalEffectBound

end

module

public import KPZ.Proofs.SHF.LimitProps.Mean
public import KPZ.Proofs.SHF.LimitProps.Independence
public import KPZ.Proofs.SHF.LimitProps.Invariance

/-!
# Properties of the limit points (SHF paper, (T3), (T4) and (a5))

Proofs of three statements of `KPZ/Statements/SHF/Setting.lean` about every reference limit point
`Z` of the mollified kernel flows:
* `KPZ.SHF.limitMean : LimitMean.Stmt` — (T4), first half (`02-setting.tex:74`): the mean measure
  of `Z_{s,t}` is `p_{t-s}(y-x) dx dy` (`LimitProps/Mean.lean`, with the uniform third moment in
  `LimitProps/MeanKernel.lean` and the limit on tests in `LimitProps/MeanLimit.lean`);
* `KPZ.SHF.limitIndependence : LimitIndependence.Stmt` — independence over disjoint intervals of
  time, (a5) of `04-stationary.tex:49` (`LimitProps/Independence.lean`);
* `KPZ.SHF.limitInvariance : LimitInvariance.Stmt` — invariance under translations in space-time
  and the reversal of time, (T3) `02-setting.tex:69-73` (`LimitProps/Invariance.lean`).
-/

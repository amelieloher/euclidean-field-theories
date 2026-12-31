module

public import KPZ.Proofs.Foundations.Law.TwoEndedLaw
public import KPZ.Proofs.Foundations.Law.Invariance
public import KPZ.Proofs.Foundations.Law.Observable
public import KPZ.Proofs.Foundations.Law.Size

/-!
# Law of the two-ended height, its invariance; `A(T)` is well defined

Root module. It proves
* `KPZ.Foundations.twoEndedLaw` (`TwoEndedLaw.Stmt`): the law of finitely many values of the
  two-ended field does not depend on the white noise (`Law/TwoEndedLaw`; `Law/Approx` and
  `Law/Mass` write the bridge mass as a measurable functional of the values of the noise at a
  fixed dense sequence of test functions);
* `KPZ.Foundations.twoEndedInvariance` (`TwoEndedInvariance.Stmt`): invariance under shear
  translation, time shift and time reversal (`Law/Invariance`; uses `MassTransform`, `MapNoise`);
* `KPZ.Foundations.growthObservable` (`GrowthObservable.Stmt`): the observable of `A` is square
  integrable and equals `log p_T(0) + 𝔉_T` almost surely (`Law/Observable`, `Law/Conv`; uses
  `TwoEndedForms`, `TwoEndedConvex`, `TwoEndedIntegrable`);
* `KPZ.Foundations.growthSizeWellDefined` (`GrowthSizeWellDefined.Stmt`): `A` does not depend on
  the white noise and equals `A^∞` (`Law/Size`).

The separability argument for `NoiseSpace` is that of `Foundations.regularVersion`.
-/

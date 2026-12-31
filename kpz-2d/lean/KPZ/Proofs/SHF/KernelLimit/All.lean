module

public import KPZ.Statements.SHF.KernelLimit
import KPZ.Proofs.SHF.KernelLimit.Tests
import KPZ.Proofs.SHF.KernelLimit.Functions
import KPZ.Proofs.SHF.KernelLimit.Moments
import KPZ.Proofs.SHF.LimitProps.Mean

/-!
# Lemma 2.3(b)–(d) of the SHF paper

Source: `paper-shf/sections/02-setting.tex:152-156` (statement), `:158-174` (proof).

The three parts are proved given the mean of limit points ((T4), `LimitMean.Stmt`):
`kernelLimit_partTests_of` (`Tests.lean`), `kernelLimit_partFunctions_of` (`Functions.lean`),
`kernelLimit_partMoments_of` (`Moments.lean`). With `KPZ.SHF.limitMean`
(`LimitProps/Mean.lean`) they hold outright.
-/

namespace KPZ.SHF

/-- **Lemma 2.3(b).** -/
public theorem kernelLimit_partTests : KernelLimit.partTests.Stmt :=
  kernelLimit_partTests_of limitMean

/-- **Lemma 2.3(c).** -/
public theorem kernelLimit_partFunctions : KernelLimit.partFunctions.Stmt :=
  kernelLimit_partFunctions_of limitMean

/-- **Lemma 2.3(d).** -/
public theorem kernelLimit_partMoments : KernelLimit.partMoments.Stmt :=
  kernelLimit_partMoments_of limitMean

end KPZ.SHF

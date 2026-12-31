module

public import KPZ.Statements.Sec09a.Tails
import KPZ.Proofs.Sec09a.Tails.NormalScore
import KPZ.Proofs.Sec09a.Tails.ExpTailA
import KPZ.Proofs.Sec09a.Tails.ExpTailB

/-!
# Lemmas 9.1 and 9.2: normal scores and exponential tails

The four statements `KPZ.normalScore_partA`, `KPZ.normalScore_partB`,
`KPZ.exponentialTail_partA` and `KPZ.exponentialTail_partB` are proved in
`KPZ.Proofs.Sec09a.Tails.NormalScore`, `.ExpTailA` and `.ExpTailB` (supported by `.GaussianFacts`,
`.ExpMeasureFacts`, `.ExpTailBasic` and `.ExpTailMoment`).

The strict monotonicity and continuity of the normal distribution function are taken from
`KPZ.Ehrhard.EhrhardType`, adapted from `NormalCDF` in
https://github.com/scottnarmstrong/Critical2DKPZ. The Mills bounds come from
`KPZ.Foundations.gaussianTail`; the entropy inequality from `KPZ.entropyInequality`
(`KPZ.Proofs.Foundations.Entropy.Variational`).
-/

public section

namespace KPZ

/-- **Lemma 9.1(a)** (normal scores). -/
theorem normalScore_partA : NormalScore.partA.Stmt := Tails.normalScore_partA_aux

/-- **Lemma 9.1(b)** (normal scores). -/
theorem normalScore_partB : NormalScore.partB.Stmt := Tails.normalScore_partB_aux

/-- **Lemma 9.2(a)** (exponential tails). -/
theorem exponentialTail_partA : ExponentialTail.partA.Stmt := Tails.exponentialTail_partA_aux

/-- **Lemma 9.2(b)** (exponential tails). -/
theorem exponentialTail_partB : ExponentialTail.partB.Stmt := Tails.exponentialTail_partB_aux

end KPZ

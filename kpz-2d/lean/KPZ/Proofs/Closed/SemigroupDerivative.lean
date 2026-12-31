module

public import KPZ.Statements.Foundations.HeightDerivative
import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup
import KPZ.Proofs.Sec05.HelfferSjostrand.Start
import KPZ.Proofs.Sec05.HelfferSjostrand.Tangent

/-!
# `KPZ.Foundations.semigroupDerivative`

The derivative of the conditional expectation in (2.4) and (2.5) follows from the
short-time moment bounds and the derivative of the flow with respect to the initial height.
-/

public section

/-- The conditional expectation derivative in (2.4) and (2.5), its continuity, and its
composition law from the Markov property. -/
theorem KPZ.Foundations.semigroupDerivative : KPZ.Foundations.SemigroupDerivative.Stmt :=
  KPZ.Foundations.semigroupDerivative_of KPZ.Foundations.smoothStart
    KPZ.Foundations.flowTangent_holds

end

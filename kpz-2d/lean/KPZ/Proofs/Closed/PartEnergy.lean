module

public import KPZ.Statements.Sec05.HelfferSjostrand
import KPZ.Proofs.Closed.SemigroupDerivative
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy
import KPZ.Proofs.Sec05.HelfferSjostrand.Start

/-!
# The energy formula for a conditional variance

Equation (2.5), the last assertion of Proposition 5.1.
-/

public section

/-- The energy formula for a conditional variance. -/
theorem KPZ.partEnergy : KPZ.FieldAtFixedParameters.partEnergy.Stmt :=
  KPZ.partEnergy_of KPZ.Foundations.smoothStart KPZ.Foundations.semigroupDerivative

end

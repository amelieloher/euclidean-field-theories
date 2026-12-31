module

public import KPZ.Statements.Sec05.HelfferSjostrand
import KPZ.Proofs.Closed.SemigroupDerivative
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito
import KPZ.Proofs.Sec05.HelfferSjostrand.Start
import KPZ.Proofs.Sec05.HelfferSjostrand.Tangent

/-!
# The Helffer–Sjöstrand equation

Equation (2.4), the fourth assertion of Proposition 5.1.
-/

public section

/-- The Helffer–Sjöstrand equation. -/
theorem KPZ.partEquation : KPZ.FieldAtFixedParameters.partEquation.Stmt :=
  KPZ.partEquation_of KPZ.Foundations.smoothStart KPZ.Foundations.flowTangent_holds
    KPZ.Foundations.semigroupDerivative KPZ.Foundations.itoMean

end

module

public import Phi44.Statements.S1314.Generator
import Phi44.Proofs.Closed.ProofsFreeStateIsTemperedGibbs
import Phi44.Proofs.S1314.Generator.Inclusion

/-! The free-state DLR identity gives the cylinder inclusion at the critical mass. -/

namespace Phi44.Proofs.Generator

/-- The critical cylinder generator agrees with the operator of the closed gradient form
on the bounded smooth cylinders, as used in the paper at line 4491. -/
public theorem critical_cylinder_inclusion {g : ℝ} (hg : 0 < g)
    (hμ : CriticalLawWellDefined g) : criticalGeneratorCylinderCore g :=
  cylinder_inclusion_of_gibbs hμ (freeStateIsTemperedGibbs g hg (criticalMass g)).1

end Phi44.Proofs.Generator

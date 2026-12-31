module

public import KPZ.Statements.SHF.Coupling
import KPZ.Proofs.SHF.Measurements
import KPZ.Proofs.SHF.TheoremB

/-!
# Theorem B of the SHF paper

Source: `paper-shf/sections/01-introduction.tex:137-163` (`t.B`), proof `paper-shf/sections/05-coupling.tex:100-127`.

Theorem B from Proposition 5.3 (`KPZ.SHF.measurementLimits`) and the conditional form `KPZ.SHF.theoremB_of`.
-/

namespace KPZ.SHF

/-- **Theorem B of the SHF paper** (weak and strong coupling of the stationary measure at every radius). -/
public theorem TheoremB.proof : TheoremB.Stmt :=
  theoremB_of measurementLimits

end KPZ.SHF

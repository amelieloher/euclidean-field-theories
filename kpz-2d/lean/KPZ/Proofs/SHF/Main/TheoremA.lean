module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.Proposition.Assembly
import KPZ.Proofs.SHF.TheoremA

/-!
# Theorem A of the SHF paper

Source: `paper-shf/sections/01-introduction.tex:90-102` (`t.A`), proof in `paper-shf/sections/04-stationary.tex`.

Theorem A from Proposition 4.1 (`KPZ.SHF.stationary`) and the conditional form `KPZ.SHF.theoremA_of`.
-/

namespace KPZ.SHF

/-- **Theorem A of the SHF paper** (the stationary measure at every limit point). -/
public theorem TheoremA.proof : TheoremA.Stmt :=
  theoremA_of stationary

end KPZ.SHF

module

public import KPZ.Statements.SHF.FreeEnergy
public import KPZ.Statements.SHF.Tsai
import KPZ.Proofs.SHF.Fluctuations.TheoremC
import KPZ.Proofs.SHF.FreeEnergy.TheoremD
import KPZ.Proofs.SHF.FreeEnergy.LargeDisks
import KPZ.Proofs.SHF.Tsai

/-!
# Theorem D and Corollary 1.2 of the SHF paper

Theorem D (`paper-shf/sections/01-introduction.tex`, proof in `paper-shf/sections/06-fluctuations.tex`) and Corollary 1.2
(large disks) from Theorem C (`KPZ.SHF.theoremC`) and their conditional forms `KPZ.SHF.theoremD_of`, `KPZ.SHF.largeDisks_of`.
The clause of Theorem D that `γ₀` does not depend on the mollifier, with Tsai's convergence as an explicit hypothesis
(`TsaiFacts`), from Theorem D and `KPZ.SHF.tsai_mollifierIndependence_of`.
-/

namespace KPZ.SHF

/-- **Theorem D of the SHF paper** (the free energy of the limit). -/
public theorem TheoremD.proof : TheoremD.Stmt :=
  theoremD_of TheoremC.proof

/-- **Corollary 1.2 of the SHF paper** (large disks). -/
public theorem largeDisks : LargeDisks.Stmt :=
  largeDisks_of TheoremC.proof

/-- **Theorem D, the independence of `γ₀` from the mollifier**, given Tsai's convergence (`TsaiFacts`). -/
public theorem Tsai.mollifierIndependence.proof : Tsai.mollifierIndependence.Stmt :=
  tsai_mollifierIndependence_of TheoremD.proof

end KPZ.SHF

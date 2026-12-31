module

public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Assembly
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartE

/-!
# Theorem C of the SHF paper

Source: `paper-shf/sections/01-introduction.tex` (Theorem C) and
`paper-shf/sections/06-fluctuations.tex` (its proof).

Parts (a)-(d) are `TheoremCProof.partsAB`, `partC`, `partD`, assembled with part (e) by
`TheoremCProof.theoremC_of_partE`; part (e) is `PartEProof.partE` (Section 6.3, from Lemma 6.2
`KPZ.SHF.diskMass`).
-/

public section

namespace KPZ.SHF

/-- **Theorem C (Fluctuations of the flow).** -/
theorem TheoremC.proof : TheoremC.Stmt :=
  TheoremCProof.theoremC_of_partE PartEProof.partE

end KPZ.SHF

module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.FreeEnergy.Mollified
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Exchange

/-!
# Theorem 6.3(c) of the SHF paper, unconditionally

Source: `paper-shf/sections/06-fluctuations.tex:233` (Theorem 6.3(c) `t.moll`), proof
`06-fluctuations.tex:267`: "(c) is `γ(v) → γ_* = γ₀ e^{-c_ρ}`".

The theorem `KPZ.SHF.mollifiedFreeEnergy_partAsymptotics_of` takes
`TheoremD.partExchange.Stmt`, which is `KPZ.SHF.theoremD_partExchange`.
-/

public section

namespace KPZ.SHF

/-- **Theorem 6.3(c) along a sequence** (`t.moll`, `paper-shf/sections/06-fluctuations.tex:233`). -/
theorem mollifiedFreeEnergy_partAsymptotics : MollifiedFreeEnergy.partAsymptotics.Stmt :=
  mollifiedFreeEnergy_partAsymptotics_of TheoremD.partExchange.proof

end KPZ.SHF

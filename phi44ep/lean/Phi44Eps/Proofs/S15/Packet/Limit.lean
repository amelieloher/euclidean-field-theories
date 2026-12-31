module

public import Phi44Eps.Statements.S15.ResponseStatements
import Phi44Eps.Proofs.Foundations.PacketWave.Targets
import Phi44Eps.Proofs.S15.LocalLimits.Main
import Phi44Eps.Proofs.S15.Spectrum.Main

/-!
# The critical limits of the variance and of the response of a wave packet

Paper `paper/phi44eps.tex`, `l.vol.packet` (line 5937), the last claim: since `v_L ∈ ℓ¹(ℤ³)`, it is a case of e.vol.l1 and of the convergence of `Γ_κ[v]` (line 5809).
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

/-- **Lemma 15.11, The wave packet**, the critical limits (`Phi44Eps.WavePacketResponse.partLimit.Stmt`; paper, `l.vol.packet`, line 5937). -/
theorem wavePacketResponseLimit : Phi44Eps.WavePacketResponse.partLimit.Stmt := by
  intro ε hε g hg ψ L hL
  have hv := (packetWaveFourier ψ L hL).1
  refine ⟨?_, fun hg' Ω _ P _ W φ hφ κ hκ => (responseLimits ε hε g hg hg' Ω P W φ hφ κ hκ).2.2.2 _ hv⟩
  simp only [pow_two]
  exact ((criticalLimitOfMoments ε hε g hg).2.2.2 _ _ hv hv).2.2

end Phi44Eps.Proofs

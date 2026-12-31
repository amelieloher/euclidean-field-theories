module

public import Phi44Eps.Statements.P1b.HeatBathExponentStmt
import Phi44Eps.Proofs.Closed.ProofsCriticalCostExponent
import Phi44Eps.Proofs.Closed.ProofsSpinDynamicsCostMobility
import Phi44Eps.Proofs.Foundations.IsingPairing.Main
import Phi44Eps.Proofs.Foundations.PacketWave.Targets
import Phi44Eps.Proofs.Main.TheoremG.Cost
import Phi44Eps.Proofs.Main.TheoremG.Main
import Phi44Eps.Proofs.S16.Start.Main
import Phi44Eps.Proofs.S18A.HeatBath.CriticalLimit
import Phi44Eps.Proofs.S18A.HeatBathCost.Mobility
import Phi44Eps.Proofs.S18A.HeatBathCost.Packet
import Phi44Eps.Proofs.S8.CriticalMass.WellDefined

/-!
# Theorem A.1: the exponents of the heat-bath dynamics

`heatBathExponents` proves Theorem A.1 (`paper/phi44eps.tex`, `t.heatbath`, lines 9355–9361; end of the proof at lines 9470–9474). For small `κ` and large `L` the inverse mobility and the half-time of the heat-bath dynamics
are comparable with the critical cost at `L^H(κ)` and with `L^α` times the critical cost at `L`. By Proposition 18.3 the logarithm of this cost at `R`, divided by `log R`, converges to a number `γ` that is the same for all
couplings, `g = ∞` included. The Langevin dynamics at `g = 1` and Theorem G identify `γ` with `mobilityExponent ε`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

open TheoremG

/-- **Theorem A.1**, the exponents of the heat-bath dynamics (`Phi44Eps.HeatBathExponents.Stmt`; paper, `t.heatbath`, line 9355). -/
theorem heatBathExponents : Phi44Eps.HeatBathExponents.Stmt := by
  obtain ⟨ε₂, hε₂, hG⟩ := dynamicExponentExists
  have all := exists_settings ((criticalCostExponent.and spinDynamicsCostMobility monotone_exponent monotone_mobility).and (heatBathCostMobility.and heatBathCostPacket ?mm ?mp)
    (monotone_exponent.and monotone_mobility) (IsMonotoneInConstants.and ?mm ?mp)) obsStartLength
  case mm =>
    intro C C' ε S S' hC hS h s₀ hs
    exact ⟨(h s₀ (hS _ _ hs)).1, (h s₀ (hS _ _ hs)).2.1, (h s₀ (hS _ _ hs)).2.2.mono fun κ h => ⟨le_ofReal_mul_of_le (hC s₀) h.1,
      h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hC s₀).2) _)⟩⟩
  case mp =>
    intro C C' ε S S' hC hS h s₀ hs ψ
    obtain ⟨D, hD, h⟩ := h s₀ (hS _ _ hs) ψ
    exact ⟨D, hD, h.mono fun L h => ⟨h.1, fun τ hτ => ⟨le_ofReal_mul_of_le (hC s₀) (h.2 τ hτ).1, (h.2 τ hτ).2⟩⟩⟩
  obtain ⟨C, s₀, ε₃, hC, -, hε₃, H⟩ := all
  refine ⟨min ε₂ (min ε₃ (1 / 10)), by positivity, fun ε hε => ?_⟩
  simp only [Set.mem_Ioo, lt_min_iff] at hε
  obtain ⟨h0, l2, l3, l5⟩ := hε
  have hobj : CriticalObjectsWellDefined ε ⊤ := CriticalMassFlow.criticalObjectsWellDefined h0.le l5.le ENNReal.zero_lt_top
  have hA2 := heatBathResponseCriticalLimit ε ⟨h0, by linarith⟩
  obtain ⟨S, ⟨⟨⟨γ, -, hN⟩, hmob⟩, hm, hp⟩, hS⟩ := H ε ⟨h0, l3⟩
  obtain ⟨wd, hG⟩ := hG ε ⟨h0, l2⟩
  obtain ⟨-, ⟨Ω, _, P, W, φ, _, hφ⟩, hG⟩ := hG 1 one_pos ENNReal.one_lt_top
  obtain ⟨-, hL, hq, -⟩ := hG Ω P W φ hφ
  obtain ⟨C', hC', h⟩ := hmob 1 s₀ one_pos ENNReal.one_lt_top (hS 1 one_pos)
  have eγ : mobilityExponent ε = γ := tendsto_nhds_unique hq (tendsto_quotient_of_cost (hN 1 s₀ one_pos (hS 1 one_pos)) hL (hC s₀) hC' (h Ω P W φ hφ))
  obtain ⟨a, b⟩ := hN ⊤ s₀ ENNReal.zero_lt_top (hS ⊤ ENNReal.zero_lt_top)
  obtain ⟨m1, m2, m3⟩ := hm s₀ (hS ⊤ ENNReal.zero_lt_top)
  refine ⟨hobj, wd, fun κ hκ => ⟨hA2.1.1 κ hκ, m1 κ hκ⟩, m2, ?_, fun ψ => ?_⟩
  · rw [eγ]
    simpa using tendsto_log_div_of_cost (β := 0) a b m2 (hC s₀) (hC s₀) (m3.mono fun κ h => by simpa using h.1) (m3.mono fun κ h => by simpa using h.2)
  · obtain ⟨_, _, hψL⟩ := packetWaveNorms ψ
    obtain ⟨D, hD, h⟩ := hp s₀ (hS ⊤ ENNReal.zero_lt_top) ψ
    refine ⟨fun L hL => ?_, eventually_atTop.1 (h.mono fun L h => h.1), fun τ hτ => ?_⟩
    · have hs := (hψL L hL).1
      exact ⟨hs, (criticalIsingPairing ε hobj _ hs).1, (criticalIsingPairing ε hobj _ hs).2, (hA2.2 _ hs).1⟩
    · exact eγ ▸ tendsto_log_div_of_cost a b tendsto_id (hC s₀) hD (h.mp (hτ.mono fun L a h => (h.2 _ a).1)) (h.mp (hτ.mono fun L a h => (h.2 _ a).2))

end Phi44Eps.Proofs

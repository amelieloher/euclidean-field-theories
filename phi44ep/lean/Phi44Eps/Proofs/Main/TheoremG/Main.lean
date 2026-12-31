module

public import Phi44Eps.Statements.P1b.DynamicExponentStmt
import Phi44Eps.Proofs.Closed.ProofsCriticalCostExponent
import Phi44Eps.Proofs.Closed.ProofsSpinDynamicsCostMobility
import Phi44Eps.Proofs.Closed.ProofsSpinDynamicsCostPacket
import Phi44Eps.Proofs.Main.TheoremF.Main
import Phi44Eps.Proofs.Main.TheoremG.Cost
import Phi44Eps.Proofs.S15.Packet.HalfTime
import Phi44Eps.Proofs.S15.Rate.Main
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Phi44Eps.Proofs.S16.Start.Main

/-!
# Theorem G: the dynamic exponent

`dynamicExponentExists` proves Theorem G (`paper/phi44eps.tex`, `t.z`, lines 384–393; proof at lines 7994–8000). Proposition 18.3 gives a number `γ(ε)`, the same for all couplings, such that the logarithm of the critical
cost at `R`, divided by `log R`, converges to `γ(ε)`. By Proposition 18.6 the inverse mobility and the half-time are comparable with this cost at `L(κ)` and with `L^α` times this cost at `L`. The case `g = 1` identifies
`γ(ε)` with `mobilityExponent ε`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

open TheoremG

/-- **Theorem G**, the dynamic exponent (`Phi44Eps.DynamicExponentExists.Stmt`; paper, `t.z`, line 384). -/
theorem dynamicExponentExists : Phi44Eps.DynamicExponentExists.Stmt := by
  obtain ⟨ε₁, hε₁, hF⟩ := exists_criticalDynamics criticalDynamics
  obtain ⟨ε₂, hε₂, h10⟩ := responseRateDependenceCritical
  obtain ⟨ε₃, hε₃, h11⟩ := wavePacketResponseHalfTime
  have all := exists_settings (criticalCostExponent.and (spinDynamicsCostMobility.and spinDynamicsCostPacket monotone_mobility ?mp) monotone_exponent (monotone_mobility.and ?mp)) obsStartLength
  case mp =>
    intro C C' ε S S' hC hS h g s₀ hg hg' hs ψ
    obtain ⟨D, hD, h⟩ := h g s₀ hg hg' (hS g s₀ hs) ψ
    exact ⟨D, hD, fun Ω _ P _ W φ hφ => (h Ω P W φ hφ).mono fun L h τ hτ => ⟨le_ofReal_mul_of_le (hC s₀) (h τ hτ).1, (h τ hτ).2⟩⟩
  obtain ⟨C, s₀, ε₄, hC, -, hε₄, H⟩ := all
  refine ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (1 / 5)), by positivity, fun ε hε => ?_⟩
  simp only [Set.mem_Ioo, lt_min_iff] at hε
  obtain ⟨h0, ⟨l1, l2⟩, ⟨l3, l4⟩, l5⟩ := hε
  have hε' : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨h0, l5.le⟩
  obtain ⟨S, ⟨⟨γ, hγ, hN⟩, hmob, hpac⟩, hS⟩ := H ε ⟨h0, l4⟩
  have quot : ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field),
      IsCriticalDynamics ε g W φ P → Tendsto (fun κ => Real.log (invMobility φ P κ) / Real.log (relaxLength ε φ P κ)) (𝓝[>] 0) (𝓝 γ) := by
    intro g hg hg' Ω _ P _ W φ hφ
    obtain ⟨C', hC', h⟩ := hmob g s₀ hg hg' (hS g hg)
    exact tendsto_quotient_of_cost (hN g s₀ hg (hS g hg)) (h10 ε h0 l2 g hg hg' Ω P W φ hφ).2.2.2.2 (hC s₀) hC' (h Ω P W φ hφ)
  obtain ⟨wd₁, Ω₁, _, P₁, W₁, φ₁, _, hφ₁⟩ := hF ε ⟨h0, l1⟩ 1 one_pos ENNReal.one_lt_top
  have num := fun κ (hκ : κ ∈ Set.Ioi (0 : ℝ)) => critical_numbers_eq responseLimits mobilityOfResponse hε' one_pos ENNReal.one_lt_top hφ₁ hκ
  have q1 : Tendsto (fun κ => Real.log (responseInvMobility (criticalZeroResponse ε 1) κ) / Real.log (responseLength ε (criticalZeroResponse ε 1) κ)) (𝓝[>] 0) (𝓝 γ) :=
    (quot 1 one_pos ENNReal.one_lt_top Ω₁ P₁ W₁ φ₁ hφ₁).congr' (eventually_nhdsWithin_of_forall fun κ hκ => by simp only [(num κ hκ).2.2.1, (num κ hκ).2.2.2])
  have eγ : mobilityExponent ε = γ := q1.limUnder_eq
  refine ⟨⟨wd₁, fun κ hκ => (num κ hκ).1, fun κ hκ => (num κ hκ).2.1, (h10 ε h0 l2 1 one_pos ENNReal.one_lt_top Ω₁ P₁ W₁ φ₁ hφ₁).2.2.2.2.congr'
    (eventually_nhdsWithin_of_forall fun κ hκ => (num κ hκ).2.2.1.symm), eγ ▸ q1, eγ ▸ hγ⟩, fun g hg hg' => ⟨(hF ε ⟨h0, l1⟩ g hg hg').1, (hF ε ⟨h0, l1⟩ g hg hg').2, ?_⟩⟩
  intro Ω _ P _ W φ hφ
  refine ⟨fun κ hκ => (mobilityOfResponse ε hε' g hg hg' Ω P W φ hφ κ hκ).1, (h10 ε h0 l2 g hg hg' Ω P W φ hφ).2.2.2.2, eγ ▸ quot g hg hg' Ω P W φ hφ, fun ψ => ⟨fun L hL => ?_, fun τ hτ => ?_⟩⟩
  · obtain ⟨a, -, -, b, -⟩ := h11 ε h0 l3 g hg hg' Ω P W φ hφ ψ L hL
    exact ⟨a, b⟩
  · obtain ⟨a, b⟩ := hN g s₀ hg (hS g hg)
    obtain ⟨C', hC', h⟩ := hpac g s₀ hg hg' (hS g hg) ψ
    have h' := (h Ω P W φ hφ).and (eventually_ge_atTop 1)
    exact eγ ▸ tendsto_log_div_of_cost a b tendsto_id (hC s₀) hC' (h'.mono fun L h => (h.1 _ (hτ L h.2)).1) (h'.mono fun L h => (h.1 _ (hτ L h.2)).2)

end Phi44Eps.Proofs

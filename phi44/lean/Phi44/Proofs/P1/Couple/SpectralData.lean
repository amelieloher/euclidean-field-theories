module

public import Phi44.Proofs.P1.Couple.CriticalSpectrum
import Phi44.Proofs.S1011.Cov.SpectralUniqueness

/-! Common spectral data for the change of Gaussian covariance in paper
lines 3356–3360. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped Topology

/-- The gap estimate and infrared lower estimate apply to a common density.
The critical spin law is also stationary and a probability law. -/
public theorem coupling_critical_spectral_data
    (hPoint : CriticalPoint.Stmt) (hCov : CriticalCovariance.Stmt)
    (hFlow : CriticalFlow.Stmt) (hStiff : FlowStiffnessEq.Stmt)
    (hExists : TunedFlowExists.Stmt) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      CriticalObjectsWellDefined g ∧ IsProbabilityMeasure (criticalLaw g) ∧
      IsTranslationInvariant (criticalLaw g) ∧
      ∃ G, IsCriticalSpectralDensity g G ∧
        (∀ᵐ p ∂volume.restrict brillouinZone, 0 < latticeSymbol p ∧ c / latticeSymbol p ≤ G p) ∧
        (∀ᵐ p ∂volume.restrict brillouinZone,
          (√(G p) - √((stiffness g * latticeSymbol p)⁻¹)) ^ 2 ≤
            C / latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹) := by
  obtain ⟨C, hC, hSpectral⟩ := coupling_critical_spectral_cost hPoint hCov hFlow hStiff hExists
  obtain ⟨g₀, hg₀, _, _, c, hc, hPoint⟩ := hPoint
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [hSpectral, Ioc_mem_nhdsGT hg₀] with g hSpectral hg
  obtain ⟨hD8, G, hG, hGap⟩ := hSpectral
  obtain ⟨_, hFree, _, _, _, _, _, _, hShift, _, J, hJ, hIR⟩ := hPoint g hg.1 hg.2
  refine ⟨hD8, (hFree (criticalMass g)).1, hShift, G, hG, ?_, ?_⟩
  · filter_upwards [hGap, ae_restrict_of_ae hIR, covariance_spectral_ae_eq hG hJ] with p ha hb he
    exact ⟨ha.1, he.symm ▸ hb.1⟩
  · exact hGap.mono fun _ h => h.2.2

end Phi44.Proofs

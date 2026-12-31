module

public import Phi44.Statements.P1b.EquilibriumDynamics
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Proofs.P1.OU.Parameters
public import Phi44.Proofs.P1.OU.CriticalSampledGaussian
import Phi44.Proofs.P1.OU.AnnularCellLaw
import Phi44.Proofs.P1.OU.SampledCellCharacteristic
import Phi44.Proofs.P1.OU.SchwartzObservationLimit
import Phi44.Proofs.P1.OU.ObservationPathLimit
import Phi44.Proofs.P1.OU.CriticalObservationInputs

/-!
# Theorem D. Equilibrium dynamics

The equilibrium scaling limit is proved by the stationary moment
bounds, the annular characteristic limit through tuned tori and the
backward heat flow, and frequency approximation of Schwartz tests.
The mobility expansion and the diffusivity inequality are obtained
from the critical flow and the zero-momentum mobility formula.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal ENNReal

namespace Phi44.Proofs

private theorem ou_small_coupling_eventually {A : ℝ → Prop}
    (h : ∃ d > (0 : ℝ), ∀ g ∈ Ioo 0 d, A g) : ∀ᶠ g : ℝ in 𝓝[>] 0, A g := by
  obtain ⟨d, hd, hA⟩ := h
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d, hd, hA⟩

/-- The equilibrium dynamics limit, including its small-coupling
mobility expansion (Theorem D, lines 208–214). -/
public theorem equilibriumDynamics_of
    (h1 : Phi44.MobilityEqLimit.Stmt) (h2 : Phi44.Mobility.Stmt) (h3 : Phi44.InfiniteVolume.Stmt)
    (h4 : Phi44.CriticalPoint.Stmt) (h5 : Phi44.TunedTori.Stmt) (h6 : Phi44.CriticalFlow.Stmt)
    (h7 : Phi44.FlowStiffnessEq.Stmt) (h8 : Phi44.TunedFlowExists.Stmt)
    (h9 : Phi44.CriticalCovariance.Stmt) (_h10 : Phi44.FreeStateLaw.Stmt)
    (_h11 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt) (h12 : Phi44.CriticalLangevinExists.Stmt)
    (_h13 : Phi44.CriticalLangevinUnique.Stmt) (h14 : Phi44.CriticalLangevinStationaryReversible.Stmt)
    (h15 : Phi44.CriticalDynamicsSupBound.Stmt) (h16 : Phi44.CriticalDynamicsTorusLimit.Stmt)
    (h17 : Phi44.TorusLangevinExists.Stmt) (h18 : Phi44.TorusLangevinStationaryReversible.Stmt)
    (h19 : Phi44.RestrictNoiseIsWhite.Stmt) (h20 : Phi44.LatticeNoiseWithInitialField.Stmt)
    (h21 : Phi44.LinearDynamicsExists.Stmt) (h22 : Phi44.LinearDynamicsUniqueLaw.Stmt)
    (h23 : Phi44.FreeFieldCovarianceIntegrable.Stmt) (_h24 : Phi44.FlowExports.Stmt)
    (_h25 : Phi44.InfraredBound.Stmt) (h26 : Phi44.ResponseIdentities.Stmt)
    (h27 : Phi44.ResponseAllMomenta.Stmt) (h28 : Phi44.ResponseComparison.Stmt)
    (h29 : Phi44.TorusSectorResponseBridge.Stmt) (h30 : Phi44.CorrectorLocalApproximation.Stmt)
    (h31 : Phi44.TorusPoissonSummation.Stmt) (h32 : Phi44.ResponseFamily.ExistsUnique.Stmt)
    (_h33 : Phi44.FormResolvent.ExistsUnique.Stmt) (h34 : Phi44.HResolventExistsUnique.Stmt) :
    Phi44.EquilibriumDynamics.Stmt := by
  obtain ⟨dExp, hdExp, hDiff, hExpansion⟩ := ou_parameter_estimates h1 h2 h3 h6 h7 h8 h12 h20
  have hD := ou_small_coupling_eventually (ou_solution_domains h1 h12 h20 h21)
  have hStat := ou_small_coupling_eventually h14
  have hReg := ou_small_coupling_eventually (ou_testedPaths_regular h15 h14)
  obtain ⟨dInit, hdInit, hInit⟩ := ou_rescaledPath_h2 h4
  have heInit : ∀ᶠ g : ℝ in 𝓝[>] 0, g ∈ Ioo 0 dInit := Ioo_mem_nhdsGT hdInit
  have hSampled := ou_small_coupling_eventually (ou_critical_sampled_annular_limit h1 h3 h2 h4
    h9 h7 h6 h8 h27 h28 h32 h26 h29 h34 h31 h5 h30 h18 h16 h17 h19 h14)
  have hCell := ou_small_coupling_eventually (ou_sampled_cell_char_error h4 h14)
  obtain ⟨dMean, hdMean, B, hB, hMean⟩ := ou_critical_test_bound h4 h14
  have hM := ou_small_coupling_eventually ⟨dMean, hdMean, hMean⟩
  have hExp : ∀ᶠ g : ℝ in 𝓝[>] 0, g ∈ Ioo 0 dExp := Ioo_mem_nhdsGT hdExp
  obtain ⟨g₀, hg₀, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hExp.and (hD.and (hStat.and (hReg.and (heInit.and (hSampled.and (hCell.and hM)))))))
  refine ⟨g₀, hg₀, ?_, ?_⟩
  · intro g hg
    obtain ⟨hgExp, hD, hStat, hReg, hgInit, hSampled, hCell, hM⟩ := hSmall hg
    obtain ⟨hLaw, hν, hη, _, hExists, hLinear⟩ := hD
    refine ⟨hLaw, hν, hη, (hDiff g hgExp).2.2, h23, hExists, hLinear, ?_⟩
    intro Ω _ P _ ξ φ hφ Ω' _ P' _ ξ' Φ hΦ n f
    have hreg (R : ℝ) (hR : 0 < R) (j : Fin n) := hReg Ω P ξ φ hφ (f j) R hR
    refine ⟨hreg, ?_⟩
    obtain ⟨hstat, hrev⟩ := hStat.2 Ω P ξ φ hφ
    have hm (R : Ioi (0 : ℝ)) : AEMeasurable (rescaledPath φ R f) P :=
      ou_rescaledPath_aemeasurable hstat R f (fun j => (hreg R R.2 j).mono fun _ h => h.2)
    have h0 : ∃ C : ℝ≥0, ∀ R : Ioi (0 : ℝ), ∫⁻ w, ‖(show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f w) 0‖ₑ ^ 2 ∂P ≤ C := by
      obtain ⟨C, hC⟩ := hInit f
      refine ⟨C, fun R => hC g hgInit hφ.initial_law R.2 (fun j => (hreg R R.2 j).mono fun _ h => ?_) (hm R)⟩
      exact ⟨by simpa only [mul_zero] using h.1 0 le_rfl, h.2⟩
    have h4' : ∀ T : ℕ, ∃ C : ℝ≥0, ∀ R : Ioi (0 : ℝ), ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ w, ‖(show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f w) t - (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f w) s‖ₑ ^ 4 ∂P ≤ C * edist s t ^ 2 := by
      intro T
      refine ⟨(ouFourthConst f).toNNReal, fun R s t _ _ => ?_⟩
      rw [ENNReal.coe_toNNReal (ouFourthConst_lt_top f).ne]
      exact ou_rescaledPath_h4 hφ hrev f R.2 (hreg R R.2) (hm R) s t
    have hmΦ := ou_linear_marginal_aestronglyMeasurable h22 hΦ
    refine ou_observation_paths_limit P P' φ hΦ h22 f hreg hm h0 h4' ?_
    intro K t ht F
    have hT := hM P ξ φ hφ
    apply ou_schwartz_observation_limit P P' φ hB.le hT hstat.1 Φ hmΦ K t _ F
    intro G b hG
    apply ou_compact_observation_limit P P' φ hB.le hT hstat.1 hΦ h23 hmΦ K t _ G hG
    intro a ha H hH
    apply ou_annular_cell_law P P' φ hΦ h23 ha K t H (fun j _ q hq => hH j q hq)
    · exact hSampled Ω P ξ φ hφ a ha K t ht H hH
    · exact hCell P ξ φ hφ K t H
  · intro ε hε
    obtain ⟨δ, hδ, _, hBound⟩ := hExpansion ε hε
    refine ⟨min δ g₀, lt_min hδ hg₀, min_le_right _ _, fun g hg => ?_⟩
    exact hBound g ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩

end Phi44.Proofs

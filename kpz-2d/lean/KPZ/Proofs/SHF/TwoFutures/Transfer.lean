module

public import KPZ.Proofs.SHF.TwoFutures.Rescale
public import KPZ.Proofs.SHF.TheoremA.TransferMain
import KPZ.Proofs.SHF.TwoFutures.Hyp
import KPZ.Proofs.SHF.LimitPoints.SeqScale

/-!
# Corollary 4.2 from θ_*: the conclusions in the unit `1` (`04-stationary.tex:7-12`)

`twoConclusions_dilate`: the conclusions `TwoFutureConclusions` of the rescaled data
`rescaleTwo S` at `θ_*`, with data `(ν', ν'', Z', Z'', Ψ')`, give those of `S` at `θ` with
`(D_R ν'_{·/R²}, D_R ν''_{·/R²}, dilate R Z', dilate R Z'', dilateEvol Ψ')`, `R = R_*(θ)`:
the conclusions of Proposition 4.1 by `TheoremAProof.conclusions_dilate`, `IsTwoFutures` since
dilations act on each random variable separately, and the joint convergence by
`stationaryObs_dilate` with `measure_rescale`, `kernels_rescale` (first future) and
`measure2_rescale`, `kernels2_rescale` (second future).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TwoFuturesProof

open TheoremAProof

variable {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The evolution in the unit `1`, from the initial measure of any family. -/
theorem ae_evolution_dilate' {R : ℝ} (hR : R ≠ 0) {ν' μ' : ℝ≥0 → Ω → Measure Plane}
    {Z' : Flow Ω} {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (h : ∀ t, ν' t =ᵐ[P] fun ω => Ψ' t (μ' 0 ω, fun q => flowPairings Z' q ω)) (t : ℝ≥0) :
    dilateFamily R ν' t =ᵐ[P] fun ω => dilateEvol hR Ψ' t (dilateFamily R μ' 0 ω,
      fun q => flowPairings (dilate R Z') q ω) := by
  filter_upwards [h (tdiv R t)] with ω hω
  simp only [dilateFamily, dilateEvol, tdiv_zero, dilateMeasure_inv hR, flowPairings_dilate hR,
    flowTestUnit_inv, hω]

variable {θ : ℝ} (S : TwoFutureSequence η (unitLength η θ)) (hdl : ∀ k, S.eps k ≤ S.side k)

/-- **Corollary 4.2 in the unit `1` from the conclusions in the unit `R_*(θ)`.** -/
public theorem twoConclusions_dilate {φ : ℕ → ℕ} [IsProbabilityMeasure P]
    {ν1 ν2 : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (h : TwoFutureConclusions η (thetaStar η) (rescaleTwo S (unitLength_pos η θ) hdl) φ P ν1 ν2
      Z1 Z2 Ψ) :
    TwoFutureConclusions η θ S φ P (dilateFamily (unitLength η θ) ν1)
      (dilateFamily (unitLength η θ) ν2) (dilate (unitLength η θ) Z1)
      (dilate (unitLength η θ) Z2) (dilateEvol (unitLength_pos η θ).ne' Ψ) := by
  have hR := unitLength_pos η θ
  have := S.prob
  obtain ⟨hC, hT, h0, hfdd⟩ := h
  have e0 (ν : ℝ≥0 → Ω → Measure Plane) : dilateFamily (unitLength η θ) ν 0 =
      fun ω => dilateMeasure (unitLength η θ) (ν 0 ω) := by
    funext ω
    simp only [dilateFamily, tdiv_zero]
  have hfl (Z : Flow Ω) : flowSigma (dilate (unitLength η θ) Z) univ ≤ flowSigma Z univ :=
    flowSigma_dilate_le hR.ne' Z fun q _ => mem_univ _
  refine ⟨conclusions_dilate S.toStationarySequence hdl hC, ?_, ?_, ?_⟩
  · obtain ⟨-, -, hlaw, hZ1, hZ2, hmeas, hind, hind12, hf1, hf2⟩ := hT
    refine ⟨rfl, fun n j => rfl, sameFddLaw_reindex hlaw (flowTestUnit hR.ne')
      (fun q ω => flowPairings_dilate hR.ne' Z2 q ω)
      (fun q ω => flowPairings_dilate hR.ne' Z1 q ω),
      LimitPointsProof.isRandomFlow_dilate hZ1 hR.ne',
      LimitPointsProof.isRandomFlow_dilate hZ2 hR.ne', ?_, ?_,
      indep_of_indep_of_le_right (indep_of_indep_of_le_left hind12 (hfl Z1)) (hfl Z2),
      ae_evolution_dilate' hR.ne' hf1, ae_evolution_dilate' hR.ne' hf2⟩
    · rw [e0]
      exact (measurable_dilateMeasure _).comp hmeas
    · rw [e0]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind
        (measureSigma_dilate_le _ _)) (sup_le_sup (hfl Z1) (hfl Z2))
  · filter_upwards [h0] with ω hω
    simp only [dilateFamily, tdiv_zero, hω]
  · refine TwoFuturesProof.fddTendsto_reindex hfdd (Sum.map (obsUnit hR.ne') (obsUnit hR.ne'))
      (fun k j => ?_) fun j => ae_of_all _ fun ω => ?_
    · rcases j with j | j
      · refine ae_of_all _ fun ω => ?_
        simp only [Sum.map_inl, Sum.elim_inl]
        exact (stationaryObs_dilate hR.ne'
          (fun t ω => measure_rescale S.toStationarySequence hR hdl (φ k) t ω)
          (kernels_rescale S.toStationarySequence hR hdl (φ k)) j ω).symm
      · have hA := stationaryObs_ae_congr (P := S.P (φ k))
          (ν := fun t => heightMeasure (S.H2 (φ k)) (unitLength η θ) t)
          (Z := kernelFlow η (S.eps (φ k)) (S.v (φ k)) (S.ξ' (φ k)))
          (ν' := fun t ω => dilateMeasure (unitLength η θ)
            (heightMeasure ((rescaleTwo S hR hdl).H2 (φ k)) (unitLength η (thetaStar η))
              (tdiv (unitLength η θ) t) ω))
          (Z' := dilate (unitLength η θ) (kernelFlow η ((rescaleTwo S hR hdl).eps (φ k))
            ((rescaleTwo S hR hdl).v (φ k)) ((rescaleTwo S hR hdl).ξ' (φ k))))
          (fun t => measure2_rescale S hR hdl (φ k) t)
          (ae_of_all _ fun ω s t _ =>
            congrFun (congrFun (congrFun (kernels2_rescale S hR hdl (φ k)) s) t) ω) j
        filter_upwards [hA] with ω hω
        simp only [Sum.map_inr, Sum.elim_inr]
        rw [hω]
        exact (stationaryObs_dilate hR.ne' (fun t ω => rfl) rfl j ω).symm
    · rcases j with j | j
      · simp only [Sum.map_inl, Sum.elim_inl]
        exact (stationaryObs_dilate hR.ne' (fun t ω => rfl) rfl j ω).symm
      · simp only [Sum.map_inr, Sum.elim_inr]
        exact (stationaryObs_dilate hR.ne' (fun t ω => rfl) rfl j ω).symm

end KPZ.SHF.TwoFuturesProof

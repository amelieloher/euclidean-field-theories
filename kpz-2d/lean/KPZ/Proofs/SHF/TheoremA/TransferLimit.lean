module

public import KPZ.Proofs.SHF.TheoremA.Sequence
import KPZ.Proofs.SHF.Units
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.LimitProps.Slab
import KPZ.Proofs.SHF.LimitPoints.Coordinates

/-!
# Theorem A from θ_*: the convergence (Th A(iii))

For `S` of length `R = R_*(θ)` and its rescaled sequence `S' = rescaleSeq S` (length `1`), the
convergence clause `IsStationaryLimitAlong` moves from `(S', ν', Z')` at `θ_*` to
`(S, D_R ν'_{·/R²}, dilate R Z')` at `θ` (`04-stationary.tex:7-8`, "By (e.reduce) the flow SHF(θ)
is SHF(θ_*) in this unit"):

* a `θ_*`-limit point `Z'` gives the `θ`-limit point `dilate R_*(θ) Z'` (definition of
  `IsLimitPoint`, `R_*(θ_*) = 1`);
* plane kernels: Lemma 2.1 (`units_partFlow`) on the plane;
* the observables: `stationaryObs_dilate` with `measure_rescale` and `kernels_rescale`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremAProof

variable {η : Mollifier}

theorem unitLength_pos (η : Mollifier) (θ : ℝ) : 0 < unitLength η θ := Real.exp_pos _

/-- The pairings of a Giry-measurable random measure. -/
theorem measurable_integral_measure' {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable fun μ : Measure X => ∫ x, f x ∂μ := by
  have e : (fun μ : Measure X => ∫ x, f x ∂μ) = fun μ => LimitProps.posNeg
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) :=
    funext fun μ => LimitProps.integral_eq_posNeg μ hf
  rw [e]
  exact LimitProps.measurable_posNeg
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf))
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg))

theorem isLimitPoint_dilate {θ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z' : Flow Ω} (h : IsLimitPoint η (thetaStar η) P Z') :
    IsLimitPoint η θ P (dilate (unitLength η θ) Z') := by
  obtain ⟨Z₀, h₀, rfl⟩ := h
  exact ⟨Z₀, h₀, by rw [unitLength_thetaStar', dilate_one]⟩

/-- Lemma 2.1 on the plane, with one noise in both units. -/
theorem sameFddLaw_plane {ε v R : ℝ} (hε : 0 < ε) (hv : 0 < v) (hR : 0 < R) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) :
    SameFddLaw P (flowPairings (kernelFlow η ε v ξ))
      P (flowPairings (dilate R (kernelFlow η (ε / R) v ξ))) := by
  have key : ∀ (l' : ℝ≥0∞), l' = ⊤ / ENNReal.ofReal R → ∀ (ξ₂ : NoiseSpace l' → Ω → ℝ),
      IsRegularWhiteNoise l' ξ₂ P → SameFddLaw P (flowPairings (kernelFlow η ε v ξ))
        P (flowPairings (dilate R (kernelFlow η (ε / R) v ξ₂))) := by
    intro l' hl' ξ₂ hξ₂
    subst hl'
    exact units_partFlow η ε v R hε hv hR ⊤ Ω Ω P P ξ ξ₂ hξ hξ₂
  exact key ⊤ (ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top).symm ξ hξ

theorem isLimitAlong_dilate {ε v : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hv : ∀ k, 0 < v k) {R : ℝ}
    (hR : 0 < R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z' : Flow Ω} (h : IsLimitAlong η (fun k => ε k / R) v P Z') :
    IsLimitAlong η ε v P (dilate R Z') := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  have h₁ : FddTendsto N.P (fun k => flowPairings (dilate R (kernelFlow η (ε k / R) (v k) (N.ξ k))))
      P (flowPairings (dilate R Z')) :=
    fddTendsto_reindex hN (flowTestUnit hR.ne') (fun k q ω => flowPairings_dilate hR.ne' _ q ω)
      (fun q ω => flowPairings_dilate hR.ne' _ q ω)
  refine fddTendsto_of_sameFddLaw h₁ (fun k q => ?_) fun k =>
    sameFddLaw_plane (hε k) (hv k) hR (N.ξ k) (N.white k)
  exact (measurable_integral_measure' (map_continuous q.1.2.2).measurable).comp
    (LimitPointsProof.measurable_kernelFlow (hε k) (hv k).le (N.white k).toIsWhiteNoise q.2)

variable {θ : ℝ} (S : StationarySequence η (unitLength η θ)) (hdl : ∀ k, S.eps k ≤ S.side k)

/-- **The convergence clause in the unit `R_*(θ)`.** -/
theorem isStationaryLimitAlong_dilate {φ : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν' : ℝ≥0 → Ω → Measure Plane} {Z' : Flow Ω}
    (h : IsStationaryLimitAlong η (thetaStar η) (rescaleSeq S (unitLength_pos η θ) hdl) φ P ν'
      Z') :
    IsStationaryLimitAlong η θ S φ P
      (fun t ω => dilateMeasure (unitLength η θ) (ν' (tdiv (unitLength η θ) t) ω))
      (dilate (unitLength η θ) Z') := by
  have hR := unitLength_pos η θ
  obtain ⟨hLP, hLA, hfdd⟩ := h
  refine ⟨isLimitPoint_dilate hLP,
    isLimitAlong_dilate (fun k => S.eps_pos _) (fun k => S.v_pos _) hR hLA, ?_⟩
  refine fddTendsto_reindex hfdd (obsUnit hR.ne') (fun k j ω => ?_) (fun j ω => ?_)
  · exact stationaryObs_dilate hR.ne' (fun t ω => measure_rescale S hR hdl (φ k) t ω)
      (kernels_rescale S hR hdl (φ k)) j ω
  · exact stationaryObs_dilate hR.ne' (fun t ω => rfl) rfl j ω

end KPZ.SHF.TheoremAProof

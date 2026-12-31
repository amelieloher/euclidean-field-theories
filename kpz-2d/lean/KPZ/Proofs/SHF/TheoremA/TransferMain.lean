module

public import KPZ.Proofs.SHF.TheoremA.TransferRest

/-!
# Theorem A from θ_*: all conclusions (`04-stationary.tex:7-12`)

`conclusions_dilate`: the conclusions `StationaryConclusions` of the rescaled sequence
`rescaleSeq S` at `θ_*`, with data `(ν', Z', Ψ')`, give those of `S` at `θ` with
`(dilateFamily R ν', dilate R Z', dilateEvol Ψ')`, `R = R_*(θ)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremAProof

variable {η : Mollifier} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
theorem shifted_dilate {R : ℝ} (hR : R ≠ 0) (ν' : ℝ≥0 → Ω → Measure Plane) (s : ℝ≥0)
    (z : Plane) (t : ℝ≥0) (ω : Ω) :
    shiftedMeasures R s z (dilateFamily R ν') t ω =
      dilateMeasure R (shiftedMeasures 1 (tdiv R s) (R⁻¹ • z) ν' (tdiv R t) ω) := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  simp only [shiftedMeasures, dilateFamily, heatMass_dilateMeasure hR, div_self h2,
    recenter_dilateMeasure hR, dilateMeasure_smul, tdiv_add, one_pow]

theorem sameFddLaw_dilate {R : ℝ} (hR : R ≠ 0) {ν₁ ν₂ ν₁' ν₂' : ℝ≥0 → Ω → Measure Plane}
    {Z₁ Z₂ Z₁' Z₂' : Flow Ω} (h : SameFddLaw P (stationaryObs ν₁' Z₁') P (stationaryObs ν₂' Z₂'))
    (h₁ : ∀ t ω, ν₁ t ω = dilateMeasure R (ν₁' (tdiv R t) ω)) (hZ₁ : Z₁ = dilate R Z₁')
    (h₂ : ∀ t ω, ν₂ t ω = dilateMeasure R (ν₂' (tdiv R t) ω)) (hZ₂ : Z₂ = dilate R Z₂') :
    SameFddLaw P (stationaryObs ν₁ Z₁) P (stationaryObs ν₂ Z₂) :=
  sameFddLaw_reindex h (obsUnit hR) (stationaryObs_dilate hR h₁ hZ₁)
    (stationaryObs_dilate hR h₂ hZ₂)

variable {θ : ℝ} (S : StationarySequence η (unitLength η θ)) (hdl : ∀ k, S.eps k ≤ S.side k)

/-- **Theorem A in the unit `1` from the conclusions in the unit `R_*(θ)`.** -/
theorem conclusions_dilate {φ : ℕ → ℕ} [IsProbabilityMeasure P]
    {ν' : ℝ≥0 → Ω → Measure Plane} {Z' : Flow Ω}
    {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (h : StationaryConclusions η (thetaStar η) (rescaleSeq S (unitLength_pos η θ) hdl) φ P ν'
      Z' Ψ') :
    StationaryConclusions η θ S φ P (dilateFamily (unitLength η θ) ν')
      (dilate (unitLength η θ) Z') (dilateEvol (unitLength_pos η θ).ne' Ψ') := by
  have hR : unitLength η θ ≠ 0 := (unitLength_pos η θ).ne'
  have h1 : unitLength η (thetaStar η) = 1 := unitLength_thetaStar' η
  obtain ⟨hlim, hmeas, hind, hev, hevae, hflow, hpast, hstat, hsymz, hsymA⟩ := h
  rw [h1] at hstat hsymz
  refine ⟨isStationaryLimitAlong_dilate S hdl hlim,
    fun t => (measurable_dilateMeasure (unitLength η θ)).comp (hmeas _), ?_, isEvolutionMap_dilate hR hev,
    ae_evolution_dilate hR hevae, fun s t hst => ?_, fun s => ?_, fun s => ?_, fun z => ?_,
    fun A hA => ?_⟩
  · -- independence of `ν_0` and the flow
    have e : dilateFamily (unitLength η θ) ν' 0 = fun ω => dilateMeasure (unitLength η θ) (ν' 0 ω) := by
      funext ω
      simp only [dilateFamily, tdiv_zero]
    rw [e]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind
      (measureSigma_dilate_le (unitLength η θ) _)) (flowSigma_dilate_le hR Z' fun q _ => mem_univ _)
  · -- the flow limits
    obtain ⟨hf₁, hf₂⟩ := hflow _ _ (tdiv_lt hR hst)
    refine ⟨flow_dilate hR (fun ς => s + ς) (fun ς => tdiv (unitLength η θ) s + ς) (fun ς => ?_) hf₁,
      flow_dilate hR (fun _ => s) (fun _ => tdiv (unitLength η θ) s) (fun _ => rfl) hf₂⟩
    simp only [coe_tdiv, add_div]
  · -- the past and the future flow
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (hpast (tdiv (unitLength η θ) s)) ?_)
      (flowSigma_dilate_le hR Z' fun q hq => ?_)
    · refine iSup₂_le fun u hu => (measureSigma_dilate_le (unitLength η θ) _).trans ?_
      exact le_iSup₂ (f := fun u (_ : u ≤ tdiv (unitLength η θ) s) => measureSigma (ν' u)) (tdiv (unitLength η θ) u)
        (tdiv_mono (unitLength η θ) hu)
    · change (tdiv (unitLength η θ) s : ℝ) ≤ q.1.1 / unitLength η θ ^ 2
      exact div_le_div_of_nonneg_right hq (sq_nonneg (unitLength η θ))
  · -- stationarity modulo scalars
    refine sameFddLaw_dilate hR (hstat (tdiv (unitLength η θ) s)) (fun t ω => ?_) ?_ (fun t ω => rfl) rfl
    · rw [shifted_dilate hR, smul_zero]
    · rw [translate_dilate hR, smul_zero]
      rfl
  · -- translations
    refine sameFddLaw_dilate hR (hsymz ((unitLength η θ)⁻¹ • z)) (fun t ω => ?_) ?_ (fun t ω => rfl) rfl
    · rw [shifted_dilate hR, tdiv_zero]
    · rw [translate_dilate hR, zero_div]
  · -- lattice isometries
    refine sameFddLaw_dilate hR (hsymA A hA) (fun t ω => ?_) (rotate_dilate A (unitLength η θ) Z')
      (fun t ω => rfl) rfl
    exact map_dilateMeasure A (unitLength η θ) _

end KPZ.SHF.TheoremAProof

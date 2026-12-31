module

public import KPZ.Proofs.SHF.TheoremA.TransferLimit

/-!
# Theorem A from θ_*: the other conclusions

The conclusions (i)-(ii) of Theorem A and (iv)-(vii) of Proposition 4.1 move from the data
`(ν', Z', Ψ')` of the rescaled sequence at `θ_*` to `ν_t = D_R ν'_{t/R²}`, `Z = dilate R Z'` and
`Ψ_t(μ, f) = D_R Ψ'_{t/R²}(D_{R⁻¹} μ, f(tests in the unit R))`, `R = R_*(θ)`
(`04-stationary.tex:7-8`; the join commutes with the change of unit, `heatJoin_dilate`).
The main statement is `conclusions_dilate`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremAProof

variable {η : Mollifier} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The measures `t ↦ D_R ν'_{t/R²}`. -/
@[expose] noncomputable def dilateFamily (R : ℝ) (ν' : ℝ≥0 → Ω → Measure Plane) :
    ℝ≥0 → Ω → Measure Plane :=
  fun t ω => dilateMeasure R (ν' (tdiv R t) ω)

/-- The evolution map in the unit `1`. -/
@[expose] noncomputable def dilateEvol {R : ℝ} (hR : R ≠ 0)
    (Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) :
    ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane :=
  fun t p => dilateMeasure R (Ψ' (tdiv R t)
    (dilateMeasure R⁻¹ p.1, fun q => p.2 (flowTestUnit (inv_ne_zero hR) q)))

omit [MeasurableSpace Ω] in
theorem measureSigma_dilate_le (R : ℝ) (μ : Ω → Measure Plane) :
    measureSigma (fun ω => dilateMeasure R (μ ω)) ≤ measureSigma μ :=
  ((measurable_dilateMeasure R).comp (Measurable.of_comap_le le_rfl)).comap_le

omit [MeasurableSpace Ω] in
theorem flowSigma_dilate_le {R : ℝ} (hR : R ≠ 0) (Z' : Flow Ω) {A B : Set FlowTest}
    (hAB : ∀ q ∈ A, flowTestUnit hR q ∈ B) : flowSigma (dilate R Z') A ≤ flowSigma Z' B := by
  refine iSup₂_le fun q hq => ?_
  have e : flowPairings (dilate R Z') q = flowPairings Z' (flowTestUnit hR q) :=
    funext fun ω => flowPairings_dilate hR Z' q ω
  rw [e]
  exact le_iSup₂ (f := fun q (_ : q ∈ B) => MeasurableSpace.comap (flowPairings Z' q)
    inferInstance) (flowTestUnit hR q) (hAB q hq)

theorem isEvolutionMap_dilate {R : ℝ} (hR : R ≠ 0)
    {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane} (h : IsEvolutionMap Ψ') :
    IsEvolutionMap (dilateEvol hR Ψ') where
  measurable t := (measurable_dilateMeasure R).comp ((h.measurable _).comp
    (((measurable_dilateMeasure _).comp measurable_fst).prodMk
      (Measurable.of_eval fun q => (measurable_pi_apply _).comp measurable_snd)))
  local_time t μ f g hfg := by
    have h2 : 0 < R ^ 2 := pow_pos (abs_pos.2 hR) 2 |>.trans_eq (sq_abs R)
    simp only [dilateEvol]
    congr 1
    refine h.local_time _ _ _ _ fun q hq ht => hfg _ ?_ ?_
    · change 0 < q.1.1 / R⁻¹ ^ 2
      exact div_pos hq (pow_pos (abs_pos.2 (inv_ne_zero hR)) 2 |>.trans_eq (sq_abs _))
    · change q.1.2.1 / R⁻¹ ^ 2 ≤ t
      rw [coe_tdiv, le_div_iff₀ h2] at ht
      rwa [inv_pow, div_inv_eq_mul]

theorem ae_evolution_dilate {R : ℝ} (hR : R ≠ 0) {ν' : ℝ≥0 → Ω → Measure Plane} {Z' : Flow Ω}
    {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (h : ∀ t, ν' t =ᵐ[P] fun ω => Ψ' t (ν' 0 ω, fun q => flowPairings Z' q ω)) (t : ℝ≥0) :
    dilateFamily R ν' t =ᵐ[P] fun ω => dilateEvol hR Ψ' t (dilateFamily R ν' 0 ω,
      fun q => flowPairings (dilate R Z') q ω) := by
  filter_upwards [h (tdiv R t)] with ω hω
  simp only [dilateFamily, dilateEvol, tdiv_zero, dilateMeasure_inv hR, flowPairings_dilate hR,
    flowTestUnit_inv, hω]

theorem tendsto_div_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ς : ℝ => ς / c) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_id.div_const c).tendsto 0)
    simp only [id, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ς hς
    exact div_pos hς hc

/-- The flow limits of P4.1(iv) in the unit `1`. -/
theorem flow_dilate {R : ℝ} (hR : R ≠ 0) {ν' : ℝ≥0 → Ω → Measure Plane} {Z' : Flow Ω}
    {s t : ℝ≥0} (a a' : ℝ → ℝ) (ha : ∀ ς, a ς / R ^ 2 = a' (ς / R ^ 2))
    (h : VagueTendstoInProbability P (fun ς ω => heatJoin (ν' (tdiv R s) ω) ς
      (Z' (a' ς) (tdiv R t) ω)) (𝓝[>] 0) (ν' (tdiv R t))) :
    VagueTendstoInProbability P (fun ς ω => heatJoin (dilateFamily R ν' s ω) ς
      (dilate R Z' (a ς) t ω)) (𝓝[>] 0) (dilateFamily R ν' t) := by
  have h2 : 0 < R ^ 2 := pow_pos (abs_pos.2 hR) 2 |>.trans_eq (sq_abs R)
  intro g
  have e : (fun ς ω => measurePairing (heatJoin (dilateFamily R ν' s ω) ς
      (dilate R Z' (a ς) t ω)) g) =
      (fun ς ω => measurePairing (heatJoin (ν' (tdiv R s) ω) ς
        (Z' (a' ς) (tdiv R t) ω)) (dilateTest hR g)) ∘ fun ς => ς / R ^ 2 := by
    funext ς ω
    simp only [Function.comp_apply, dilateFamily, dilate_eq_dilatePair, heatJoin_dilate hR,
      measurePairing_dilateMeasure hR, ha]
    rfl
  have e' : (fun ω => measurePairing (dilateFamily R ν' t ω) g) =
      fun ω => measurePairing (ν' (tdiv R t) ω) (dilateTest hR g) := by
    funext ω
    exact measurePairing_dilateMeasure hR _ g
  rw [e, e']
  exact (h (dilateTest hR g)).comp (tendsto_div_nhdsGT h2)

end KPZ.SHF.TheoremAProof

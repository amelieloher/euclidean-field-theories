module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.LimitProps.Slab
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mass

/-!
# The pairings of the torus kernels are functions of the noise in their slab of time

The torus version (side `l`, `ε ≤ l`) of `KPZ.SHF.LimitProps.ae_pairing_slab` (which is for the
plane, `l = ⊤`), with the same proof: `Foundations.locality` with the whole torus as the tube,
applied to the endpoint law `c⁻¹ F(x,y) p_{t-s}(y-x) dx dy`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

private theorem measurable_section {Ω : Type*} [MeasurableSpace Ω]
    {g : (Plane × Plane) × Ω → ℝ≥0∞} (hg : Measurable g) (ω : Ω) :
    Measurable fun z => g (z, ω) :=
  hg.comp measurable_prodMk_right

private theorem measurable_lintegral_section {Ω : Type*} [MeasurableSpace Ω]
    {g : (Plane × Plane) × Ω → ℝ≥0∞} (hg : Measurable g) {w : Plane × Plane → ℝ≥0∞}
    (hw : Measurable w) : Measurable fun ω => ∫⁻ z, w z * g (z, ω) :=
  ((hw.comp measurable_fst).mul hg).lintegral_prod_left'

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- The heat factor of the kernels. -/
private theorem measurable_heat (r : ℝ) :
    Measurable fun z : Plane × Plane => ENNReal.ofReal (heatKernel r (z.2 - z.1)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

/-- **A lower integral of the flow is a function of the noise in its slab**, for a measurable
`F ≥ 0` with `∬ F p_{t-s} < ∞`. -/
public theorem ae_lintegral_slab_side (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s < t) {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F)
    (hc : ∫⁻ z, F z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) ≠ ⊤) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseSigma ξ (Icc s t ×ˢ univ)] G ∧
      (fun ω => ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω)) =ᵐ[P] G := by
  set h : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))
  have hh : Measurable h := measurable_heat (t - s)
  let M : (Plane × Plane) × Ω → ℝ≥0∞ := fun q =>
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc s t ∩ Icc s t) X q.2) ∂bridge s t q.1.1 q.1.2
  have hM : Measurable M := by
    have := Foundations.Measurability.measurable_inner η hd hv hl
      hξ.measurable_uncurry (I := Icc s t) measurableSet_Icc s t (G := fun _ => 1)
      measurable_const
    simpa only [one_mul] using this
  have hflow (ω : Ω) : ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω) =
      ∫⁻ z, F z * h z * M (z, ω) := by
    have hTK : Measurable fun z : Plane × Plane =>
        transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω :=
      hh.mul (measurable_section hM ω)
    rw [kernelFlow, lintegral_withDensity_eq_lintegral_mul _ hTK hF]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, transitionKernel, h, M]
    ring
  set c := ∫⁻ z, F z * h z with hc_def
  by_cases hc0 : c = 0
  · refine ⟨fun _ => 0, measurable_const, Filter.Eventually.of_forall fun ω => ?_⟩
    have hz : (fun z => F z * h z) =ᵐ[volume] 0 := (lintegral_eq_zero_iff (hF.mul hh)).1 hc0
    change ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω) = 0
    rw [hflow]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hz] with z hz'
    simp only [Pi.zero_apply] at hz' ⊢
    rw [hz', zero_mul]
  obtain ⟨g, hgm, hg⟩ := Foundations.locality η d v l hd hv hdl Ω P ξ hξ (Icc s t)
    measurableSet_Icc s t hst (fun _ => univ) (fun _ => isClosed_univ)
  set R := {p : ℝ × Plane | p.1 ∈ Icc s t ∩ Icc s t ∧
    ∃ b ∈ (fun _ : ℝ => (univ : Set Plane)) p.1, torusNorm l (p.2 - b) ≤ d / 8} with hR_def
  have hR : R ⊆ Icc s t ×ˢ univ := fun p hp => ⟨hp.1.1, trivial⟩
  let μ₀ : Measure (Plane × Plane) := c⁻¹ • volume.withDensity fun z => F z * h z
  have hμ₀ : IsProbabilityMeasure μ₀ := by
    constructor
    simp only [μ₀, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hc0 hc
  have hloc := hg (Kernel.const Ω μ₀) inferInstance
  refine ⟨fun ω => ∫⁻ z, (F z * h z) * g (z, ω),
    Measurable.mono (@measurable_lintegral_section Ω (noiseSigma ξ R) g hgm _ (hF.mul hh))
      (Foundations.Regional.noiseSigma_mono hR) le_rfl, ?_⟩
  filter_upwards [hloc] with ω hω
  have htube : tubeMass η d v ξ (Icc s t) s t (Kernel.const Ω μ₀) (fun _ => univ) ω =
      c⁻¹ * ∫⁻ z, F z * h z * M (z, ω) := by
    simp only [tubeMass, mem_univ, implies_true, ofPred_true, indicator_univ, Kernel.const_apply,
      μ₀, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_withDensity_eq_lintegral_mul _ (hF.mul hh) (measurable_section hM ω)
  have hgω : ∫⁻ z, g (z, ω) ∂μ₀ = c⁻¹ * ∫⁻ z, (F z * h z) * g (z, ω) := by
    simp only [μ₀, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_withDensity_eq_lintegral_mul _ (hF.mul hh)
      (@measurable_section Ω (noiseSigma ξ R) g hgm ω)
  change ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω) = _
  rw [htube, Kernel.const_apply, hgω] at hω
  rw [hflow, ← one_mul (∫⁻ z, F z * h z * M (z, ω)), ← ENNReal.mul_inv_cancel hc0 hc, mul_assoc,
    hω, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

/-- **The pairings of the kernels are functions of the noise in their slab**, almost surely. -/
public theorem ae_pairing_slab_side (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P)
    (q : FlowTest) :
    ∃ G : Ω → ℝ, Measurable[noiseSigma ξ (Icc q.1.1 q.1.2.1 ×ˢ univ)] G ∧
      flowPairings (kernelFlow η d v ξ) q =ᵐ[P] G := by
  have hr : 0 < q.1.2.1 - q.1.1 := sub_pos.2 q.2
  obtain ⟨G₁, hG₁, he₁⟩ := ae_lintegral_slab_side η hd hv hl hdl hξ q.2
    (ENNReal.measurable_ofReal.comp (map_continuous q.1.2.2).measurable)
    (LimitProps.lintegral_test_heat_ne_top q.1.2.2 hr)
  obtain ⟨G₂, hG₂, he₂⟩ := ae_lintegral_slab_side η hd hv hl hdl hξ q.2
    (ENNReal.measurable_ofReal.comp (map_continuous (-q.1.2.2)).measurable)
    (LimitProps.lintegral_test_heat_ne_top (-q.1.2.2) hr)
  refine ⟨fun ω => LimitProps.posNeg (G₁ ω) (G₂ ω),
    @LimitProps.measurable_posNeg Ω (noiseSigma ξ (Icc q.1.1 q.1.2.1 ×ˢ univ)) _ _ hG₁ hG₂, ?_⟩
  filter_upwards [he₁, he₂] with ω h₁ h₂
  rw [flowPairings, pairing, LimitProps.integral_eq_posNeg _ (map_continuous q.1.2.2).measurable]
  simp only [Function.comp_apply, CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply] at h₁ h₂
  rw [h₁, h₂]

end KPZ.SHF.StationaryProof

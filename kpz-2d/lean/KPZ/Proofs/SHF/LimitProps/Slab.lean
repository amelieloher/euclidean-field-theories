module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The pairings of the kernels are functions of the noise in their slab of time

For a regular white noise `ξ` on the plane and a test `(s, t, f)` with `s < t`, the pairing
`∫ f d𝒵_{s,t}` agrees almost surely with a function that is measurable for the σ-algebra of
the noise in `[s, t] × ℝ²` (`ae_pairing_slab`).

The proof applies `Foundations.Locality` (with the whole plane as the tube) to the endpoint law
`c⁻¹ F(x,y) p_{t-s}(y-x) dx dy`, `F = f⁺` or `f⁻`, `c` its mass: the mass of this law is
`c⁻¹ ∫ F d𝒵_{s,t}`, and Locality gives it almost surely as an integral of a regional version.
The Bochner pairing is a fixed measurable function of the two lower integrals
(`integral_eq_posNeg`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitProps

/-- The value of `∫ f dμ` from `∫⁻ f⁺ dμ` and `∫⁻ f⁻ dμ`. -/
public noncomputable def posNeg (a b : ℝ≥0∞) : ℝ :=
  if a ≠ ⊤ ∧ b ≠ ⊤ then a.toReal - b.toReal else 0

/-- `posNeg` is measurable. -/
public theorem measurable_posNeg {α : Type*} [MeasurableSpace α] {a b : α → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun x => posNeg (a x) (b x) := by
  unfold posNeg
  refine Measurable.ite ?_ ((ha.ennreal_toReal).sub hb.ennreal_toReal) measurable_const
  exact ((measurableSet_singleton ⊤).compl.preimage ha).inter
    ((measurableSet_singleton ⊤).compl.preimage hb)

private theorem ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
  · simp [max_eq_left h]

/-- The Bochner integral through the positive and the negative part, for every measure. -/
public theorem integral_eq_posNeg {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂μ = posNeg (∫⁻ x, ENNReal.ofReal (f x) ∂μ) (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) := by
  rw [posNeg]
  split_ifs with H
  · obtain ⟨h₁, h₂⟩ := H
    have hp : Integrable (fun x => max (f x) 0) μ :=
      ⟨(hf.max measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => le_max_right _ _)).2
          (by simpa only [Pi.zero_apply, ofReal_max_zero] using lt_top_iff_ne_top.2 h₁)⟩
    have hn : Integrable (fun x => max (-f x) 0) μ :=
      ⟨(hf.neg.max measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => le_max_right _ _)).2
          (by simpa only [Pi.zero_apply, ofReal_max_zero] using lt_top_iff_ne_top.2 h₂)⟩
    have hi : Integrable f μ :=
      (hp.sub hn).congr (Filter.Eventually.of_forall fun x => max_zero_sub_eq_self (f x))
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  · exact integral_undef fun hi => H ⟨hi.lintegral_lt_top.ne, hi.neg.lintegral_lt_top.ne⟩

private theorem measurable_section {Ω : Type*} [MeasurableSpace Ω]
    {g : (Plane × Plane) × Ω → ℝ≥0∞} (hg : Measurable g) (ω : Ω) :
    Measurable fun z => g (z, ω) :=
  hg.comp measurable_prodMk_right

private theorem measurable_lintegral_section {Ω : Type*} [MeasurableSpace Ω]
    {g : (Plane × Plane) × Ω → ℝ≥0∞} (hg : Measurable g) {w : Plane × Plane → ℝ≥0∞}
    (hw : Measurable w) : Measurable fun ω => ∫⁻ z, w z * g (z, ω) :=
  ((hw.comp measurable_fst).mul hg).lintegral_prod_left'

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The heat factor of the kernels. -/
private theorem measurable_heat (r : ℝ) :
    Measurable fun z : Plane × Plane => ENNReal.ofReal (heatKernel r (z.2 - z.1)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

/-- **A lower integral of the flow is a function of the noise in its slab**, for a measurable
`F ≥ 0` with `∬ F p_{t-s} < ∞`. -/
public theorem ae_lintegral_slab (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F)
    (hc : ∫⁻ z, F z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) ≠ ⊤) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseSigma ξ (Icc s t ×ˢ univ)] G ∧
      (fun ω => ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω)) =ᵐ[P] G := by
  set h : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))
  have hh : Measurable h := measurable_heat (t - s)
  let M : (Plane × Plane) × Ω → ℝ≥0∞ := fun q =>
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc s t ∩ Icc s t) X q.2) ∂bridge s t q.1.1 q.1.2
  have hM : Measurable M := by
    have := Foundations.Measurability.measurable_inner η hd hv (l := ⊤) (by simp)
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
  obtain ⟨g, hgm, hg⟩ := Foundations.locality η d v ⊤ hd hv le_top Ω P ξ hξ (Icc s t)
    measurableSet_Icc s t hst (fun _ => univ) (fun _ => isClosed_univ)
  set R := {p : ℝ × Plane | p.1 ∈ Icc s t ∩ Icc s t ∧
    ∃ b ∈ (fun _ : ℝ => (univ : Set Plane)) p.1, torusNorm ⊤ (p.2 - b) ≤ d / 8} with hR_def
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

/-- The heat kernel is at most `(2π r)⁻¹`. -/
public theorem heatKernel_le {r : ℝ} (hr : 0 < r) (x : Plane) :
    heatKernel r x ≤ (2 * Real.pi * r)⁻¹ := by
  unfold heatKernel
  have h₁ : Real.exp (-‖x‖ ^ 2 / (2 * r)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have h₂ : 0 ≤ (2 * Real.pi * r)⁻¹ := by positivity
  nlinarith

/-- A compactly supported continuous test has a finite integral against the heat kernel. -/
public theorem lintegral_test_heat_ne_top (f : C_c(Plane × Plane, ℝ)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (heatKernel r (z.2 - z.1)) ≠ ⊤ := by
  have hi : Integrable f :=
    (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport
  refine ne_top_of_le_ne_top (b := (∫⁻ z, ENNReal.ofReal (f z)) *
    ENNReal.ofReal (2 * Real.pi * r)⁻¹) (ENNReal.mul_ne_top hi.lintegral_lt_top.ne
      ENNReal.ofReal_ne_top) ?_
  rw [← lintegral_mul_const (f := fun z => ENNReal.ofReal (f z)) _
    (ENNReal.measurable_ofReal.comp (map_continuous f).measurable)]
  exact lintegral_mono fun z => mul_le_mul_right (ENNReal.ofReal_le_ofReal (heatKernel_le hr _)) _

/-- **The pairings of the kernels are functions of the noise in their slab**, almost surely. -/
public theorem ae_pairing_slab (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (q : FlowTest) :
    ∃ G : Ω → ℝ, Measurable[noiseSigma ξ (Icc q.1.1 q.1.2.1 ×ˢ univ)] G ∧
      flowPairings (kernelFlow η d v ξ) q =ᵐ[P] G := by
  have hr : 0 < q.1.2.1 - q.1.1 := sub_pos.2 q.2
  obtain ⟨G₁, hG₁, he₁⟩ := ae_lintegral_slab η hd hv hξ q.2
    (ENNReal.measurable_ofReal.comp (map_continuous q.1.2.2).measurable)
    (lintegral_test_heat_ne_top q.1.2.2 hr)
  obtain ⟨G₂, hG₂, he₂⟩ := ae_lintegral_slab η hd hv hξ q.2
    (ENNReal.measurable_ofReal.comp (map_continuous (-q.1.2.2)).measurable)
    (lintegral_test_heat_ne_top (-q.1.2.2) hr)
  refine ⟨fun ω => posNeg (G₁ ω) (G₂ ω),
    @measurable_posNeg Ω (noiseSigma ξ (Icc q.1.1 q.1.2.1 ×ˢ univ)) _ _ hG₁ hG₂, ?_⟩
  filter_upwards [he₁, he₂] with ω h₁ h₂
  rw [flowPairings, pairing, integral_eq_posNeg _ (map_continuous q.1.2.2).measurable]
  simp only [Function.comp_apply, CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply] at h₁ h₂
  rw [h₁, h₂]

end KPZ.SHF.LimitProps

module

public import KPZ.Proofs.Sec06.Futures.Conditional
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec06.Futures.ProductLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditional independence of the two future noises, in the sampling
formula of the proof of Lemma 6.7. -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

public theorem integrable_noisePairWeight {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Height) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    {w₁ w₂ : Height × Ω → ℝ} (hm₁ : Measurable w₁) (hm₂ : Measurable w₂)
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (h₁ : (∫⁻ z, ENNReal.ofReal |w₁ z| ^ (2 : ℕ) ∂μ.prod P) ≤ A ^ (2 : ℕ))
    (h₂ : (∫⁻ z, ENNReal.ofReal |w₂ z| ^ (2 : ℕ) ∂μ.prod P) ≤ B ^ (2 : ℕ)) :
    Integrable (noisePairWeight w₁ w₂) (observationInputLaw μ P) := by
  let F₁ := fun z => ENNReal.ofReal |w₁ z|
  let F₂ := fun z => ENNReal.ofReal |w₂ z|
  have hm₁' : Measurable F₁ := (continuous_abs.measurable.comp hm₁).ennreal_ofReal
  have hm₂' : Measurable F₂ := (continuous_abs.measurable.comp hm₂).ennreal_ofReal
  have hc₁ := conditional_firstMoment_bound μ P hm₁' h₁
  have hc₂ := conditional_firstMoment_bound μ P hm₂' h₂
  let G₁ (h : Height) := ∫⁻ ω, F₁ (h,ω) ∂P
  let G₂ (h : Height) := ∫⁻ ω, F₂ (h,ω) ∂P
  have hg₁ : Measurable G₁ := hm₁'.lintegral_prod_right'
  have hg₂ : Measurable G₂ := hm₂'.lintegral_prod_right'
  have hm : Measurable (noisePairWeight w₁ w₂) :=
    (hm₁.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hm₂.comp (measurable_fst.prodMk measurable_snd.snd))
  have he (z : Height × (Ω × Ω)) : ‖noisePairWeight w₁ w₂ z‖ₑ = F₁ (z.1,z.2.1) * F₂ (z.1,z.2.2) := by
    rw [noisePairWeight, enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ z, ‖noisePairWeight w₁ w₂ z‖ₑ ∂μ.prod (P.prod P)) < ⊤
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  simp_rw [he]
  have hh (h : Height) : (∫⁻ ω : Ω × Ω, F₁ (h,ω.1) * F₂ (h,ω.2) ∂P.prod P) = G₁ h * G₂ h :=
    lintegral_prod_mul (hm₁'.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (hm₂'.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hh]
  refine (lintegral_cauchySchwarz μ hg₁ hg₂).trans_lt ?_
  apply ENNReal.mul_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top (ENNReal.pow_ne_top hA) hc₁)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top (ENNReal.pow_ne_top hB) hc₂)

/-- The endpoint kernel can be chosen measurably and equals the actual
lifted product of maximisers almost everywhere. -/
public theorem futureEndpointKernel {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {η : Mollifier} {d v T : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hv : 0 ≤ v) (hT : 0 ≤ T) {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (n : ℕ) :
    ∃ κ : Kernel (Height × Ω) (Fin n → Plane), IsMarkovKernel κ ∧
      ∀ᵐ z ∂μ.prod P, κ z = Measure.pi (fun _ : Fin n => maximiser 1 (flow η d v ξ 0 T z.1 z.2) 0) := by
  let : IsProbabilityMeasure μ := hμ.1
  let H (z : Height × Ω) := flow η d v ξ 0 T z.1 z.2
  obtain ⟨hH, _, hper, _, _, _⟩ := Foundations.flowBasic η d v l hd hv
    ((ENNReal.ofReal_le_one.mpr hd₁).trans hl) hlt Ω P ξ hξ 0 T hT
  obtain ⟨m,hm,ha⟩ := maximiserSampleKernel (zero_lt_one.trans_le hl) hlt one_pos n
  let κ := m.comap H hH
  refine ⟨κ,inferInstanceAs (IsMarkovKernel (m.comap H hH)), ?_⟩
  have hh := (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ.2.1
  have hω := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hper
  filter_upwards [hh,hω] with z hz hω
  rw [show κ z = m (H z) from Kernel.comap_apply _ _ _]
  exact ha (H z) (hω z.1 hz.1).1

/-- At fixed input data the three position blocks have the specified product
law, including when a block has no positions. -/
public theorem observation_blocks_law {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v T : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (n₀ n₁ n₂ r₁ r₂ : ℕ) (z : Height × (Ω × Ω))
    [IsFiniteMeasure (maximiser (1+T) z.1 0)]
    [IsFiniteMeasure (maximiser 1 (flow η d v ξ 0 T z.1 z.2.1) 0)]
    [IsFiniteMeasure (maximiser 1 (flow η d v ξ 0 T z.1 z.2.2) 0)] :
    let a : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    ((Measure.pi (fun _ : Fin n₀ => maximiser (1+T) z.1 0)).prod
      ((Measure.pi (fun _ : Fin n₁ => maximiser 1 (flow η d v ξ 0 T z.1 z.2.1) 0)).prod
        (Measure.pi (fun _ : Fin n₂ => maximiser 1 (flow η d v ξ 0 T z.1 z.2.2) 0)))).map
      joinBlocks = Measure.pi (fun i => observationMaximiser η d v ξ T z (a.group i)) := by
  let a : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
  let μ : Fin (n₀+n₁+n₂) → Measure Plane := fun i =>
    observationMaximiser η d v ξ T z (a.group i)
  have he₀ (i : Fin n₀) : μ ⟨i, by omega⟩ = maximiser (1+T) z.1 0 := by
    simp [μ, observationMaximiser, ObservationShape.group, a, i.isLt]
  have he₁ (i : Fin n₁) : μ ⟨n₀+i, by omega⟩ = maximiser 1 (flow η d v ξ 0 T z.1 z.2.1) 0 := by
    have hh : ¬ n₀+(i:ℕ) < n₀ := by omega
    have hh' : n₀+(i:ℕ) < n₀+n₁ := by omega
    simp [μ, observationMaximiser, ObservationShape.group, a, hh, hh']
  have he₂ (i : Fin n₂) : μ ⟨n₀+n₁+i, by omega⟩ =
      maximiser 1 (flow η d v ξ 0 T z.1 z.2.2) 0 := by
    have hh : ¬ n₀+n₁+(i:ℕ) < n₀ := by omega
    have hh' : ¬ n₀+n₁+(i:ℕ) < n₀+n₁ := by omega
    simp [μ, observationMaximiser, ObservationShape.group, a, hh, hh']
  let : ∀ i, IsFiniteMeasure (μ i) := fun i => by
    by_cases h : (i : ℕ) < n₀
    · rw [show μ i = _ from he₀ ⟨i,h⟩]
      infer_instance
    by_cases h' : (i : ℕ) < n₀+n₁
    · let j : Fin n₁ := ⟨i-n₀, by omega⟩
      have hj : (⟨n₀+j, by omega⟩ : Fin (n₀+n₁+n₂)) = i := Fin.ext (by dsimp [j]; omega)
      rw [← hj, he₁]
      infer_instance
    · let j : Fin n₂ := ⟨i-(n₀+n₁), by omega⟩
      have hj : (⟨n₀+n₁+j, by omega⟩ : Fin (n₀+n₁+n₂)) = i := Fin.ext (by dsimp [j]; omega)
      rw [← hj, he₂]
      infer_instance
  have hh := joinBlocks_law (n₀ := n₀) (n₁ := n₁) (n₂ := n₂) μ
  change _ = Measure.pi μ
  simpa only [he₀,he₁,he₂] using hh

end KPZ.Futures

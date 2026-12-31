module

public import KPZ.Proofs.Sec06.ShortInitial.TestBounds
import KPZ.Proofs.Sec06.Futures.ProductLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.TorusMeasures.WeightedKernel
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Construction of the observation law for all four position groups.
The conditional kernels follow Sec06/Futures/Sampling. -/

open MeasureTheory ProbabilityTheory Set KPZ.Foundations
open scoped ENNReal

namespace KPZ.ShortInitial

private def indexedHeight {Ω : Type} (H : Height × Ω → Height) (i : Fin 4)
    (z : Height × (Ω × Ω)) : Height :=
  if i = 0 ∨ i = 1 then z.1 else if i = 2 then H (z.1,z.2.1) else H (z.1,z.2.2)

private theorem measurable_indexedHeight {Ω : Type} [MeasurableSpace Ω]
    {H : Height × Ω → Height} (hH : Measurable H) (i : Fin 4) :
    Measurable (indexedHeight H i) := by
  by_cases h : i = 0 ∨ i = 1
  · rw [show indexedHeight H i = Prod.fst from funext fun _ => ite_eq_left h]
    exact measurable_fst
  by_cases hh : i = 2
  · rw [show indexedHeight H i = fun z => H (z.1,z.2.1) from funext fun _ => by
      simp only [indexedHeight, ite_eq_right h, ite_eq_left hh]]
    exact hH.comp (measurable_fst.prodMk measurable_snd.fst)
  · rw [show indexedHeight H i = fun z => H (z.1,z.2.2) from funext fun _ => by
      simp only [indexedHeight, ite_eq_right h, ite_eq_right hh]]
    exact hH.comp (measurable_fst.prodMk measurable_snd.snd)

private theorem observationKernel {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {η : Mollifier} {d v T : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hv : 0 ≤ v) (hT : 0 ≤ T) {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (shape : ObservationShape) :
    ∃ κ : Kernel (Height × (Ω × Ω)) (Fin shape.positions → Plane), IsMarkovKernel κ ∧
      ∀ᵐ z ∂observationInputLaw μ P, κ z = Measure.pi
        (fun i : Fin shape.positions => observationMaximiser η d v ξ T z (shape.group i)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let M := observationInputLaw μ P
  let A := Height × (Ω × Ω)
  have hl₀ := zero_lt_one.trans_le hl
  have hdL := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  obtain ⟨hflow, _, hperiod, _, _, _⟩ :=
    Foundations.flowBasic η d v l hd hv hdL hlt Ω P ξ hξ 0 T hT
  obtain ⟨k₀,hk₀,ha₀⟩ := maximiserMeasurable.2.2.2 (1+T) (by linarith) l hl₀ hlt 0
  obtain ⟨k₁,hk₁,ha₁⟩ := maximiserMeasurable.2.2.2 1 one_pos l hl₀ hlt 0
  let g := indexedHeight (fun z : Height × Ω => flow η d v ξ 0 T z.1 z.2)
  have hg (i : Fin 4) : Measurable (g i) := measurable_indexedHeight hflow i
  let k (i : Fin 4) : Kernel A Plane :=
    if i = 0 then k₀.comap (g i) (hg i) else k₁.comap (g i) (hg i)
  let hk : ∀ i, IsMarkovKernel (k i) := fun i => by
    unfold k
    split_ifs <;> infer_instance
  let kg (i : Fin shape.positions) := k (shape.group i)
  let : ∀ i, IsMarkovKernel (kg i) := fun i => hk (shape.group i)
  obtain ⟨κ,hκ,hπ⟩ := Futures.exists_kernel_pi shape.positions kg
  have hper : ∀ᵐ z : A ∂M, IsPeriodic l z.1 ∧
      IsPeriodic l (flow η d v ξ 0 T z.1 z.2.1) ∧ IsPeriodic l (flow η d v ξ 0 T z.1 z.2.2) := by
    have hh : ∀ᵐ z : A ∂M, IsPeriodic l z.1 :=
      (measurePreserving_fst (μ := μ) (ν := P.prod P)).quasiMeasurePreserving.ae
        (hμ.2.1.mono fun _ hh => hh.1)
    have hω : ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
        IsPeriodic l (flow η d v ξ 0 T h ω) := hperiod.mono fun _ hw h hh => (hw h hh).1
    have h₁ : ∀ᵐ z : A ∂M, ∀ h : Height, IsPeriodic l h →
        IsPeriodic l (flow η d v ξ 0 T h z.2.1) :=
      ((measurePreserving_fst (μ := P) (ν := P)).comp
        (measurePreserving_snd (μ := μ) (ν := P.prod P))).quasiMeasurePreserving.ae hω
    have h₂ : ∀ᵐ z : A ∂M, ∀ h : Height, IsPeriodic l h →
        IsPeriodic l (flow η d v ξ 0 T h z.2.2) :=
      ((measurePreserving_snd (μ := P) (ν := P)).comp
        (measurePreserving_snd (μ := μ) (ν := P.prod P))).quasiMeasurePreserving.ae hω
    filter_upwards [hh,h₁,h₂] with z hz h₁ h₂
    exact ⟨hz,h₁ _ hz,h₂ _ hz⟩
  have hagree : ∀ᵐ z : A ∂M, κ z = Measure.pi
      (fun i : Fin shape.positions => observationMaximiser η d v ξ T z (shape.group i)) := by
    filter_upwards [hper] with z hz
    rw [hπ]
    congr 1
    funext j
    let i := shape.group j
    change k i z = observationMaximiser η d v ξ T z i
    by_cases h₀ : i = 0
    · simp [k,g,indexedHeight,h₀,ha₀ _ hz.1, observationMaximiser]
    by_cases h₁ : i = 1
    · simp [k,g,indexedHeight,h₁,ha₁ _ hz.1, observationMaximiser]
    by_cases h₂ : i = 2
    · simp [k,g,indexedHeight,h₂,ha₁ _ hz.2.1, observationMaximiser]
    · simp [k,g,indexedHeight,h₀,h₁,h₂,ha₁ _ hz.2.2, observationMaximiser]
  exact ⟨κ,hκ,hagree⟩

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T u : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

@[expose] public noncomputable def heightFactor (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (a : ObservationShape) (z : Height × (Ω × Ω)) : ℝ :=
  (smoothedHeight 1 (flow η d v ξ 0 T z.1 z.2.1) 0 - smoothedHeight (1 + T) z.1 0) ^
    a.firstPower *
  (smoothedHeight 1 (flow η d v ξ 0 T z.1 z.2.2) 0 - smoothedHeight (1 + T) z.1 0) ^
    a.secondPower

public theorem sample_probability (hl : 1 ≤ l) (hlt : l < ⊤)
    (hw : WeakCoupling η u d v) (hT : 0 ≤ T)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) :
    ∀ᵐ z ∂observationInputLaw μ P, IsPeriodic l z.1 ∧
      ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hh : ∀ᵐ z ∂observationInputLaw μ P, IsPeriodic l z.1 :=
    (measurePreserving_fst (μ := μ) (ν := P.prod P)).quasiMeasurePreserving.ae
      (hμ.2.1.mono fun _ hh => hh.1)
  have hp := (Foundations.flowBasic η d v l hw.d_pos hw.v_pos.le
    ((ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl) hlt Ω P ξ hξ 0 T hT).2.2.1
  have hπ := measurePreserving_snd (μ := μ) (ν := P.prod P)
  have h₁ := ((measurePreserving_fst (μ := P) (ν := P)).comp hπ).quasiMeasurePreserving.ae hp
  have h₂ := ((measurePreserving_snd (μ := P) (ν := P)).comp hπ).quasiMeasurePreserving.ae hp
  have prob {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) :
      IsProbabilityMeasure (maximiser s h 0) := by
    obtain ⟨κ,hκ,he⟩ := maximiserMeasurable.2.2.2 s hs l (zero_lt_one.trans_le hl) hlt 0
    rw [← he h hh]
    infer_instance
  filter_upwards [hh,h₁,h₂] with z hz hz₁ hz₂
  refine ⟨hz, fun i => ?_⟩
  fin_cases i
  · simpa [observationMaximiser] using prob (show 0 < 1+T by linarith) hz
  · simpa [observationMaximiser] using prob one_pos hz
  · simpa [observationMaximiser] using prob one_pos (hz₁ _ hz).1
  · simpa [observationMaximiser] using prob one_pos (hz₂ _ hz).1

public theorem observation_exists (hl : 1 ≤ l) (hlt : l < ⊤)
    (hw : WeakCoupling η u d v) (hT : 0 ≤ T)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (a : ObservationShape) (hi : Integrable (heightFactor η d v ξ T a) (observationInputLaw μ P)) :
    ∃ ν, IsObservation η d v μ P ξ T a ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let M := observationInputLaw μ P
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.prod (P.prod P)))
  let W := hi.aestronglyMeasurable.mk (heightFactor η d v ξ T a)
  have hm : Measurable W := hi.aestronglyMeasurable.measurable_mk
  obtain ⟨κ,hκ,hagree⟩ := observationKernel hl hlt hw.d_pos hw.d_le_one hw.v_pos.le hT hξ hμ a
  let : IsMarkovKernel κ := hκ
  have hrow : Integrable (fun z => ∫ _X, |W z| ∂κ z) M.toSignedMeasure.totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
    simp only [integral_const, probReal_univ, one_smul]
    exact (hi.congr hi.aestronglyMeasurable.ae_eq_mk).abs
  obtain ⟨σ,hσ,_⟩ := Foundations.weightedPositionKernelIntegral _ a.positions M.toSignedMeasure κ
    (W ∘ Prod.fst) (hm.comp measurable_fst) (fun z => integrable_const (W z)) hrow
  refine ⟨σ.map (projectPositions l), project_eq hl hlt σ, fun f hf hp hb => ?_⟩
  obtain ⟨hint, hval⟩ := hσ f hf ⟨1,hb⟩
  have he : observationSampleIntegral η d v ξ T a f =ᵐ[M]
      (fun z => ∫ X, W z * f X ∂κ z) := by
    filter_upwards [hagree, hi.aestronglyMeasurable.ae_eq_mk] with z hz hwz
    rw [hz, integral_const_mul, show W z = _ from hwz.symm]
    rfl
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure] at hint
  refine ⟨hint.congr he.symm, ?_⟩
  rw [project_integral hl _ hf hb, integral_congr_ae he]
  simp only [periodic_project hl hp]
  rw [hval]
  have hmul : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm _ _
  unfold integrateSigned
  rw [hmul, VectorMeasure.integral_toSignedMeasure]
  rfl

end KPZ.ShortInitial

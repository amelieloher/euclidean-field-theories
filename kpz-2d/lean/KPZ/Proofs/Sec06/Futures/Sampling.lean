module

public import KPZ.Proofs.Sec06.Futures.ProductLaw
public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Conditional sampling of an observation, with the probability-kernel
versions specified by the maximiser measurability theorem
(the proof of Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial KPZ.Foundations
open scoped ENNReal

namespace KPZ.Futures

public theorem measurable_valueAlong_obs {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    (hflow : Measurable (fun z : Height × Ω => flow η d v ξ 0 T z.1 z.2)) :
    Measurable (fun z : Height × Ω => valueAlong η d v ξ (1+T) T z.1 0 z.2) := by
  unfold valueAlong
  exact (maximiserMeasurable.1.comp ((measurable_const.prodMk hflow).prodMk measurable_const)).sub
    (maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_const))

/-- The probability kernel of a tuple drawn from one maximiser. -/
public theorem maximiserSampleKernel {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∃ κ : Kernel Height (Fin n → Plane), IsMarkovKernel κ ∧ ∀ h : Height, IsPeriodic l h →
      κ h = Measure.pi (fun _ : Fin n => maximiser s h 0) := by
  obtain ⟨k, hk, ha⟩ := maximiserMeasurable.2.2.2 s hs l hl hlt 0
  let : ∀ i : Fin n, IsMarkovKernel ((fun _ : Fin n => k) i) := fun _ => hk
  obtain ⟨κ,hκ,hπ⟩ := exists_kernel_pi n (fun _ => k)
  refine ⟨κ,hκ,fun h hh => ?_⟩
  rw [hπ, ha h hh]

/-- The first and second copies of a measurable function of the height and
one noise sample, evaluated on the independent product. -/
@[expose] public def noisePairWeight {Ω : Type} (w₁ w₂ : Height × Ω → ℝ)
    (z : Height × (Ω × Ω)) : ℝ :=
  w₁ (z.1,z.2.1) * w₂ (z.1,z.2.2)

private theorem measurable_noisePairWeight {Ω : Type} [MeasurableSpace Ω]
    {w₁ w₂ : Height × Ω → ℝ} (h₁ : Measurable w₁) (h₂ : Measurable w₂) :
    Measurable (noisePairWeight w₁ w₂) :=
  (h₁.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (h₂.comp (measurable_fst.prodMk measurable_snd.snd))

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
  obtain ⟨κ,hκ,hπ⟩ := exists_kernel_pi shape.positions kg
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

/-- Averaging the weighted observation kernel constructs the signed observation
and gives its integral on every periodic unit test. -/
public theorem exists_observation (hWeight : Foundations.WeightedPositionKernelIntegral.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {η : Mollifier} {d v T : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v) (hT : 0 ≤ T)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    (n₀ n₁ n₂ r₁ r₂ : ℕ)
    (hW : Integrable
      (noisePairWeight (fun z => valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₁)
        (fun z => valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₂)) (observationInputLaw μ P)) :
    ∃ ν : PositionMeasures (n₀+n₁+n₂),
      IsObservation η d v μ P ξ T ⟨n₀,0,n₁,n₂,r₁,r₂⟩ ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let shape : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
  let M := observationInputLaw μ P
  let W := noisePairWeight (fun z => valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₁)
    (fun z => valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₂)
  let A := Height × (Ω × Ω)
  have hl₀ := zero_lt_one.trans_le hl
  have hdL := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  have hflow := Foundations.flowBasic η d v l hd hv hdL hlt Ω P ξ hξ 0 T hT
  have hY := measurable_valueAlong_obs hflow.1
  have hWm : Measurable W := measurable_noisePairWeight (hY.pow_const _) (hY.pow_const _)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.prod (P.prod P)))
  obtain ⟨κ,hκ,hagree⟩ := observationKernel hl hlt hd hd₁ hv hT hξ hμ shape
  let : IsMarkovKernel κ := hκ
  have hi : Integrable (fun z => ∫ X, |W z| ∂κ z) M := by
    have he (z : A) : (∫ X, |W z| ∂κ z) = |W z| := by
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp_rw [he]
    exact hW.abs
  obtain ⟨σ,hσ,_⟩ := hWeight A shape.positions M.toSignedMeasure κ (W ∘ Prod.fst)
    (hWm.comp measurable_fst) (fun z => show Integrable (fun _ => W z) (κ z) from integrable_const _) (by
      rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
      exact hi)
  let ν := σ.map (projectPositions l)
  have hproj : IsProjectedMeasure l ν := projected_map (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne' σ
  refine ⟨ν,hproj,fun f hfm hfp hfb => ?_⟩
  obtain ⟨hint, hval⟩ := hσ f hfm ⟨1,hfb⟩
  have he : observationSampleIntegral η d v ξ T shape f =ᵐ[M]
      (fun z => ∫ X, W z * f X ∂κ z) := by
    filter_upwards [hagree] with z hz
    rw [hz, integral_const_mul]
    unfold observationSampleIntegral W noisePairWeight valueAlong
    rw [show 1+T-T = (1:ℝ) by ring]
  have hi' : Integrable (fun z => ∫ X, W z * f X ∂κ z) M := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure] at hint
    exact hint
  refine ⟨hi'.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  change integrateSigned (σ.map (projectPositions l)) f = _
  rw [integrateSigned_map_bounded _ (measurable_project _ _) hfm hfb, periodic_comp_project hfp, hval,
    integrateSigned_toMeasure]
  rfl

end KPZ.Futures

module

public import KPZ.Proofs.Sec06.Futures.PairSampling
public import KPZ.Proofs.Sec06.Futures.PairIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Conditional evaluation of the signed observation on a joint test
(the proof of Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

private theorem readout_keep_initial {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {P : Measure A} [IsProbabilityMeasure P]
    (κ : Kernel A C) [IsMarkovKernel κ] (μ : Measure B) [IsProbabilityMeasure μ]
    {w : A → ℝ} (hw : Measurable w) (hi : Integrable w P) {f : B × C → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    (∫ a, w a * ∫ z, f z ∂μ.prod (κ a) ∂P) =
      ∫ Y, ∫ a, w a * ∫ X, f (Y,X) ∂κ a ∂P ∂μ := by
  let g (z : A × B) := w z.1 * ∫ X, f (z.2,X) ∂κ z.1
  let k : Kernel (A × B) C := κ.comap Prod.fst measurable_fst
  have hg (a : A) (b : B) : g (a,b) = w a * ∫ X, f (b,X) ∂k (a,b) := by
    rw [Kernel.comap_apply]
  have hm : Measurable (fun z : A × B => ∫ X, f (z.2,X) ∂k z) := by
    let F (z : A × B) (X : C) := f (z.2,X)
    have hF : Measurable (Function.uncurry F) :=
      hf.comp (measurable_fst.snd.prodMk measurable_snd)
    exact (hF.stronglyMeasurable.integral_kernel_prod_right (κ := k)).measurable
  have hgm : Measurable g := by
    have hh : g = fun z => w z.1 * ∫ X, f (z.2,X) ∂k z := funext fun z => hg z.1 z.2
    rw [hh]
    exact (hw.comp measurable_fst).mul hm
  have hgi : Integrable g (P.prod μ) := by
    have hdom : Integrable (fun z : A × B => |M| * |w z.1|) (P.prod μ) :=
      (hi.abs.comp_fst (ν := μ)).const_mul _
    refine hdom.mono' hgm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖w z.1 * ∫ X, f (z.2,X) ∂κ z.1‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (w _), mul_comm |M|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hh := norm_integral_le_of_norm_le_const (μ := κ z.1) (f := fun X => f (z.2,X))
      (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le ((hM (z.2,X)).trans (le_abs_self _)))
    rwa [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hh
  have he (a : A) :
      (w a * ∫ z, f z ∂μ.prod (κ a)) = ∫ b, g (a,b) ∂μ := by
    rw [integral_prod f (Trial.integrable_bounded hf hM), ← integral_const_mul]
  simp_rw [he]
  exact integral_integral_swap hgi

public theorem observation_conditionalIntegral {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} [IsProbabilityMeasure μ]
    {n₀ n₁ n₂ r₁ r₂ : ℕ} {ν : PositionMeasures (n₀+n₁+n₂)}
    (hν : IsObservation η d v μ P ξ T ⟨n₀,0,n₁,n₂,r₁,r₂⟩ ν)
    (κ₀ : Kernel Height (Fin n₀ → Plane)) [IsMarkovKernel κ₀]
    (κ₁ : Kernel (Height × Ω) (Fin n₁ → Plane)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel (Height × Ω) (Fin n₂ → Plane)) [IsMarkovKernel κ₂]
    (hκ₀ : ∀ᵐ h ∂μ, κ₀ h = Measure.pi (fun _ : Fin n₀ => maximiser (1+T) h 0))
    (hκ₁ : ∀ᵐ z ∂μ.prod P, κ₁ z = Measure.pi (fun _ : Fin n₁ => maximiser 1 (flow η d v ξ 0 T z.1 z.2) 0))
    (hκ₂ : ∀ᵐ z ∂μ.prod P, κ₂ z = Measure.pi (fun _ : Fin n₂ => maximiser 1 (flow η d v ξ 0 T z.1 z.2) 0))
    (hp₀ : ∀ᵐ h : Height ∂μ, IsProbabilityMeasure (maximiser (1+T) h 0))
    (hp₁ : ∀ᵐ z ∂μ.prod P, IsProbabilityMeasure (maximiser 1 (flow η d v ξ 0 T z.1 z.2) 0))
    (w₁ w₂ : Height × Ω → ℝ)
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) (hi₁ : Integrable w₁ (μ.prod P))
    (hi₂ : Integrable w₂ (μ.prod P))
    (he₁ : ∀ z, (r₁.factorial : ℝ) * w₁ z = valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₁)
    (he₂ : ∀ z, (r₂.factorial : ℝ) * w₂ z = valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₂)
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    let R (h : Height) := ∫ Y₀, conditionalReadout P κ₁ w₁ (fun Y₁ =>
      conditionalReadout P κ₂ w₂ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h) h ∂κ₀ h
    Integrable R μ ∧ integrateSigned ν f = (r₁.factorial : ℝ) * r₂.factorial * ∫ h, R h ∂μ := by
  let shape : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
  let S := observationSampleIntegral η d v ξ T shape f
  obtain ⟨hSi,hval⟩ := hν.2 f hf.1 hf.2.1 hf.2.2
  change Integrable S (μ.prod (P.prod P)) at hSi
  change integrateSigned ν f = ∫ z, S z ∂μ.prod (P.prod P) at hval
  have h₁ : ∀ᵐ h ∂μ, ∀ᵐ ω ∂P, κ₁ (h,ω) =
      Measure.pi (fun _ : Fin n₁ => maximiser 1 (flow η d v ξ 0 T h ω) 0) :=
    Measure.ae_ae_of_ae_prod hκ₁
  have h₂ : ∀ᵐ h ∂μ, ∀ᵐ ω ∂P, κ₂ (h,ω) =
      Measure.pi (fun _ : Fin n₂ => maximiser 1 (flow η d v ξ 0 T h ω) 0) :=
    Measure.ae_ae_of_ae_prod hκ₂
  have hp₁' := Measure.ae_ae_of_ae_prod hp₁
  let R (h : Height) := ∫ Y₀, conditionalReadout P κ₁ w₁ (fun Y₁ =>
    conditionalReadout P κ₂ w₂ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h) h ∂κ₀ h
  let c : ℝ := (r₁.factorial : ℝ) * r₂.factorial
  suffices hh : (fun h => ∫ ω, S (h,ω) ∂P.prod P) =ᵐ[μ] (fun h => c * R h) by
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have hh' : Integrable (fun h => c * R h) μ := hSi.integral_prod_left.congr hh
    refine ⟨?_, ?_⟩
    · have hR := hh'.const_mul c⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hR
      exact hR
    · change integrateSigned ν f = c * ∫ h, R h ∂μ
      rw [hval, integral_prod S hSi, integral_congr_ae hh, integral_const_mul]
  filter_upwards [hκ₀,h₁,h₂,hi₁.prod_right_ae,hi₂.prod_right_ae,hp₀,hp₁'] with
    h h₀ h₁ h₂ hi₁h hi₂h hp₀h hp₁h
  let k₁ := κ₁.comap (Prod.mk h) (measurable_const.prodMk measurable_id)
  let k₂ := κ₂.comap (Prod.mk h) (measurable_const.prodMk measurable_id)
  let k₀₁ := Kernel.const Ω (κ₀ h) ×ₖ k₁
  let F (s : ((Fin n₀ → Plane) × (Fin n₁ → Plane)) × (Fin n₂ → Plane)) :=
    f (joinBlocks (s.1.1,s.1.2,s.2))
  have hFm : Measurable F := hf.1.comp ((measurable_joinBlocks _ _ _).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  let H (ω : Ω × Ω) :=
    w₁ (h,ω.1) * w₂ (h,ω.2) * ∫ z, F z ∂(k₀₁ ω.1).prod (k₂ ω.2)
  have he : (fun ω : Ω × Ω => S (h,ω)) =ᵐ[P.prod P]
      (fun ω => (r₁.factorial : ℝ) * r₂.factorial * H ω) := by
    filter_upwards [(measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae h₁,
      (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae h₂,
      (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hp₁h,
      (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hp₁h] with
      ω hw₁ hw₂ hp₁ω hp₂ω
    have hM := observation_blocks_law η d v T ξ n₀ n₁ n₂ r₁ r₂ (h,ω)
    unfold S observationSampleIntegral
    change
      (smoothedHeight 1 (flow η d v ξ 0 T h ω.1) 0 - smoothedHeight (1+T) h 0)^r₁ *
      (smoothedHeight 1 (flow η d v ξ 0 T h ω.2) 0 - smoothedHeight (1+T) h 0)^r₂ *
      (∫ X : Fin (n₀+n₁+n₂) → Plane, f X ∂Measure.pi (fun i =>
        observationMaximiser η d v ξ T (h,ω) (shape.group i))) = _
    rw [← hM]
    let m :=
      (Measure.pi (fun _ : Fin n₀ => maximiser (1+T) h 0)).prod
        ((Measure.pi (fun _ : Fin n₁ => maximiser 1 (flow η d v ξ 0 T h ω.1) 0)).prod
          (Measure.pi (fun _ : Fin n₂ => maximiser 1 (flow η d v ξ 0 T h ω.2) 0)))
    change
      (smoothedHeight 1 (flow η d v ξ 0 T h ω.1) 0 - smoothedHeight (1+T) h 0)^r₁ *
      (smoothedHeight 1 (flow η d v ξ 0 T h ω.2) 0 - smoothedHeight (1+T) h 0)^r₂ *
      (∫ X, f X ∂m.map joinBlocks) = _
    rw [integral_map (measurable_joinBlocks _ _ _).aemeasurable hf.1.aestronglyMeasurable]
    dsimp only [m]
    rw [← h₀, ← hw₁, ← hw₂]
    simp only [H, k₀₁, k₁, k₂, Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]
    have hm' : Measurable (fun z : (Fin n₀ → Plane) × ((Fin n₁ → Plane) × (Fin n₂ → Plane)) =>
        f (joinBlocks z)) := hf.1.comp (measurable_joinBlocks _ _ _)
    rw [← (measurePreserving_prodAssoc (μa := κ₀ h) (μb := κ₁ (h,ω.1)) (μc := κ₂ (h,ω.2))).map_eq,
      integral_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
        hm'.aestronglyMeasurable]
    have hY (ω : Ω) : smoothedHeight 1 (flow η d v ξ 0 T h ω) 0 - smoothedHeight (1+T) h 0 =
        valueAlong η d v ξ (1+T) T h 0 ω := by unfold valueAlong; rw [show 1+T-T = (1:ℝ) by ring]
    rw [hY, hY, ← he₁ (h,ω.1), ← he₂ (h,ω.2)]
    change _ * (∫ z, F z ∂((κ₀ h).prod (κ₁ (h,ω.1))).prod (κ₂ (h,ω.2))) = _
    ring
  change (∫ ω, S (h,ω) ∂P.prod P) = c * R h
  rw [integral_congr_ae he, integral_const_mul]
  change c * (∫ ω, H ω ∂P.prod P) = c * R h
  congr 1
  have hh := pair_readout_integral P P k₀₁ k₂ (w₁ := fun a => w₁ (h,a))
    (w₂ := fun a => w₂ (h,a))
    (hw₁.comp (measurable_const.prodMk measurable_id)) hi₁h
    (hw₂.comp (measurable_const.prodMk measurable_id)) hi₂h hFm (fun X => hf.2.2 _)
  dsimp only [H]
  rw [hh]
  let g (Y₀ : Fin n₀ → Plane) (Y₁ : Fin n₁ → Plane) :=
    conditionalReadout P κ₂ w₂ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h
  have hgm : Measurable (Function.uncurry g) :=
    conditionalReadout_slice_measurable P κ₂ hw₂ hFm h
  have hgb (Y₀ : Fin n₀ → Plane) (Y₁ : Fin n₁ → Plane) :
      |g Y₀ Y₁| ≤ ∫ b, |w₂ (h,b)| ∂P := by
    dsimp only [g]
    have hm : Measurable (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) :=
      hFm.comp ((measurable_const (a := (Y₀,Y₁))).prodMk measurable_id)
    exact (conditionalReadout_abs P κ₂ hi₂h hm (fun _ => hf.2.2 _)).trans_eq (one_mul _)
  simp only [k₀₁, Kernel.prod_apply, Kernel.const_apply]
  change (∫ a, w₁ (h,a) * ∫ z, g z.1 z.2 ∂(κ₀ h).prod (k₁ a) ∂P) = _
  exact readout_keep_initial k₁ (κ₀ h) (hw₁.comp (measurable_const.prodMk measurable_id)) hi₁h
    hgm (fun z => hgb z.1 z.2)

end KPZ.Futures

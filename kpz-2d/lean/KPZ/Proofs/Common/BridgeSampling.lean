module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Foundations.Measurability.Mass

/-! Measurability and lower integrals for sampled bridges. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

open Foundations.Measurability Removal

public theorem prod_mono_left {Ω X : Type} {mΩ : MeasurableSpace Ω}
    [mX : MeasurableSpace X] {H : MeasurableSpace Ω} (hH : H ≤ mΩ) :
    H.prod mX ≤ mΩ.prod mX :=
  (by simpa only [MeasurableSpace.comap_id] using
    (show @Measurable (Ω × X) (Ω × X) (mΩ.prod mX) (H.prod mX) id from
      ((measurable_id'' hH).comp (@measurable_fst Ω X mΩ mX)).prodMk
      (@measurable_snd Ω X mΩ mX)).comap_le)

public theorem prod_mono_right {Ω X : Type} {mΩ : MeasurableSpace Ω}
    [mX : MeasurableSpace X] {C : MeasurableSpace Ω} (hC : C ≤ mΩ) :
    mX.prod C ≤ mX.prod mΩ :=
  (by simpa only [MeasurableSpace.comap_id] using
    (show @Measurable (X × Ω) (X × Ω) (mX.prod mΩ) (mX.prod C) id from
      (@measurable_fst X Ω mX mΩ).prodMk
      ((measurable_id'' hC).comp (@measurable_snd X Ω mX mΩ))).comap_le)

public theorem measurable_bridgeKernel_comp {Ω : Type} [mΩ : MeasurableSpace Ω]
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] (s t : ℝ)
    {H : MeasurableSpace Ω} (hν : Measurable[H] (fun ω => ν ω)) :
    Measurable[H] (fun ω => (bridgeKernel s t ∘ₖ ν) ω) :=
  ((bridgeKernel s t) ∘ₖ @kernelOn Ω _ mΩ _ H ν hν).measurable

public theorem lintegral_compProd_mul_of_indep {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hind : Indep H C P)
    (K : @Kernel Ω Path mΩ _) [IsMarkovKernel K] (hK : Measurable[H] (fun ω => K ω))
    {f : Ω × Path → ℝ≥0∞} (hf : Measurable[H.prod inferInstance] f)
    {w : Path × Ω → ℝ≥0∞} (hw : Measurable[(inferInstance : MeasurableSpace Path).prod C] w)
    (hmean : ∀ X, (∫⁻ ω, w (X, ω) ∂P) = 1) :
    (∫⁻ p, f p * w (p.2, p.1) ∂(P ⊗ₘ K)) = ∫⁻ p, f p ∂(P ⊗ₘ K) := by
  let _ : MeasurableSpace Ω := mΩ
  have hf' : Measurable f := hf.mono (prod_mono_left hH) le_rfl
  have hw' : Measurable w := hw.mono (prod_mono_right hC) le_rfl
  have hfw : Measurable (fun p : Ω × Path => f p * w (p.2, p.1)) :=
    hf'.mul (hw'.comp measurable_swap)
  rw [Measure.lintegral_compProd hfw,
    Measure.lintegral_compProd hf']
  have hsplit := measurable_split_integral (@kernelOn Ω Path mΩ _ H K hK) hf hw
  have hdiag := lintegral_diagonal hH hC hind hsplit
  change (∫⁻ ω, ∫⁻ X, f (ω, X) * w (X, ω) ∂K ω ∂P) =
    (∫⁻ ω, ∫⁻ ω', ∫⁻ X, f (ω, X) * w (X, ω') ∂K ω ∂P ∂P) at hdiag
  rw [hdiag]
  apply lintegral_congr
  intro ω
  have hm : Measurable (Function.uncurry (fun ω' X => f (ω, X) * w (X, ω'))) :=
    (hf'.comp (measurable_const.prodMk measurable_snd)).mul (hw'.comp measurable_swap)
  change (∫⁻ ω', ∫⁻ X, f (ω, X) * w (X, ω') ∂K ω ∂P) = _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun X => ?_
  have hwX : Measurable (fun ω' => w (X, ω')) := hw'.comp measurable_prodMk_left
  rw [lintegral_const_mul _ hwX, hmean, mul_one]

public theorem setLIntegral_mass_ratio {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Kernel Ω Path} [IsMarkovKernel K]
    {M N : Ω → ℝ≥0∞} (hM : Measurable M) (hN : Measurable N)
    (hMfin : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤)
    {f : Ω × Path → ℝ≥0∞} (hf : Measurable f)
    {A : Set (Ω × Path)} (hA : MeasurableSet A) :
    (∫⁻ p in A, M p.1 / N p.1 ∂(P ⊗ₘ K).withDensity
      (fun p => (M p.1)⁻¹ * f p)) =
      ∫⁻ p in A, (N p.1)⁻¹ * f p ∂(P ⊗ₘ K) := by
  have hm := hM.comp (measurable_fst : Measurable (Prod.fst : Ω × Path → Ω))
  have hn := hN.comp (measurable_fst : Measurable (Prod.fst : Ω × Path → Ω))
  have hρ : Measurable (fun p : Ω × Path => (M p.1)⁻¹ * f p) := hm.inv.mul hf
  have hr : Measurable (fun p : Ω × Path => M p.1 / N p.1) := hm.div hn
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hρ hr hA]
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  have hae : ∀ᵐ p ∂(P ⊗ₘ K), M p.1 ≠ 0 ∧ M p.1 ≠ ⊤ :=
    Measure.ae_compProd_of_ae_fst K
      ((measurableSet_eq_fun hM measurable_const).compl.inter
        (measurableSet_eq_fun hM measurable_const).compl) hMfin
  filter_upwards [hae] with p ⟨h0, ht⟩
  simp only [Pi.mul_apply, div_eq_mul_inv]
  calc
    (M p.1)⁻¹ * f p * (M p.1 * (N p.1)⁻¹) =
        ((M p.1)⁻¹ * M p.1) * ((N p.1)⁻¹ * f p) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 ht, one_mul]

public theorem ae_eq_compProd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Kernel Ω Path) [IsMarkovKernel K]
    {f g : Ω × Path → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ ω ∂P, ∀ᵐ X ∂K ω, f (ω, X) = g (ω, X)) :
    f =ᵐ[P ⊗ₘ K] g :=
  Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun hf hg) h

public theorem measurable_weight_section {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ))
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ) {G : Path → ℝ≥0∞}
    (hG : Measurable G) (ω : Ω) :
    Measurable (fun X => G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) :=
  (measurable_factor η hd hv hl hξ hI s t hG).comp (measurable_id.prodMk measurable_const)

public theorem pathMass_eq_zero_iff {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ))
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ) (ν : Kernel Ω (Plane × Plane))
    [IsMarkovKernel ν] {G : Path → ℝ≥0∞} (hG : Measurable G) (ω : Ω) :
    pathMass η d v ξ I s t ν G ω = 0 ↔ G =ᵐ[(bridgeKernel s t ∘ₖ ν) ω] 0 := by
  have hm (ω : Ω) : Measurable fun X => G X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) :=
    (measurable_factor η hd hv hl hξ hI s t hG).comp (measurable_id.prodMk measurable_const)
  rw [pathMass_eq_lintegral_comp η ξ I s t ν hm ω, lintegral_eq_zero_iff (hm ω)]
  apply eventually_congr
  refine Eventually.of_forall fun X => ?_
  have hp : ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  simp only [Pi.zero_apply, mul_eq_zero, hp, or_false]

end KPZ

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional variance for GapResamplePair, P2:L6184–6185
The integral over two independent draws gives twice the variance. A stationary kernel
supported on the fibres of an observation represents conditional expectation.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapResamplePair

/-- The square difference of two independent draws integrates to twice the variance. -/
theorem integral_sq_sub_prod {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ p, (f p.1 - f p.2) ^ 2 ∂μ.prod μ) = 2 * variance f μ := by
  have hf₁ := hf.comp_measurePreserving
    (measurePreserving_fst : MeasurePreserving Prod.fst (μ.prod μ) μ)
  have hf₂ := hf.comp_measurePreserving
    (measurePreserving_snd : MeasurePreserving Prod.snd (μ.prod μ) μ)
  have hmul := hf₁.integrable_mul hf₂
  simp only [Function.comp_def] at hmul
  have he (p : X × X) :
      (f p.1 - f p.2) ^ 2 = f p.1 ^ 2 + f p.2 ^ 2 - 2 * (f p.1 * f p.2) := by ring
  simp_rw [he]
  have hi₁ : Integrable (fun p : X × X => f p.1 ^ 2) (μ.prod μ) := hf₁.integrable_sq
  have hi₂ : Integrable (fun p : X × X => f p.2 ^ 2) (μ.prod μ) := hf₂.integrable_sq
  have hi₃ : Integrable (fun p : X × X => 2 * (f p.1 * f p.2)) (μ.prod μ) :=
    hmul.const_mul 2
  calc
    _ = (∫ p, f p.1 ^ 2 + f p.2 ^ 2 ∂μ.prod μ) -
        ∫ p, 2 * (f p.1 * f p.2) ∂μ.prod μ := integral_sub (hi₁.add hi₂) hi₃
    _ = ((∫ p, f p.1 ^ 2 ∂μ.prod μ) + ∫ p, f p.2 ^ 2 ∂μ.prod μ) -
        2 * (∫ p, f p.1 * f p.2 ∂μ.prod μ) := by
      congr 1
      · exact integral_add hi₁ hi₂
      · exact integral_const_mul _ _
    _ = _ := by
      rw [integral_fun_fst (fun x => f x ^ 2), integral_fun_snd (fun x => f x ^ 2),
        integral_prod_mul, variance_eq_sub hf]
      simp [measureReal_def, Pi.pow_apply]
      ring

private theorem integral_stationary {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (K : Kernel X X) [IsMarkovKernel K]
    (hK : K ∘ₘ μ = μ) {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, ∫ y, f y ∂K x ∂μ) = ∫ x, f x ∂μ := by
  have he : (K ∘ₖ Kernel.const Unit μ) () = μ := hK
  exact (Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ) (η := K)
    (he.symm ▸ hf)).symm.trans (by rw [he])

/-- A stationary kernel depending only on an observation and carried by its fibres
represents conditional expectation given that observation. -/
theorem condExp_eq_kernel {X Y : Type*} [mX : MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {read : X → Y} (hr : Measurable read)
    (K : Kernel X X) [IsMarkovKernel K]
    (hK : K ∘ₘ μ = μ) (Kread : Kernel Y X) (he : ∀ x, K x = Kread (read x))
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, read y = read x)
    {f : X → ℝ} (hf : Measurable f) (hfi : Integrable f μ) :
    (fun x => ∫ y, f y ∂K x) =ᵐ[μ] μ[f | MeasurableSpace.comap read inferInstance] := by
  let m := MeasurableSpace.comap read inferInstance
  have hm : m ≤ mX := hr.comap_le
  let g : X → ℝ := fun x => ∫ y, f y ∂K x
  have hgmeas : StronglyMeasurable[m] g := by
    have hread : @Measurable X Y m _ read := measurable_iff_comap_le.mpr le_rfl
    have hgread : StronglyMeasurable (fun u => ∫ y, f y ∂Kread u) :=
      hf.stronglyMeasurable.integral_kernel
    simpa only [g, he, Function.comp_def] using hgread.comp_measurable hread
  have hgint : Integrable g μ := by
    have hi : Integrable f (K ∘ₘ μ) := hK.symm ▸ hfi
    exact (Measure.integrable_integral_norm_of_integrable_comp hi).mono
      (hgmeas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x =>
        (norm_integral_le_integral_norm _).trans (le_abs_self _))
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfi (fun _ _ _ => hgint.integrableOn)
    (fun s hsm _ => ?_) hgmeas.aestronglyMeasurable
  have hsm' : MeasurableSet[mX] s := hm s hsm
  rw [← integral_indicator hsm', ← integral_indicator hsm']
  have hcongr : (fun x => s.indicator g x) =ᵐ[μ] fun x => ∫ y, s.indicator f y ∂K x := by
    obtain ⟨A, _, hA⟩ := MeasurableSpace.measurableSet_comap.mp hsm
    filter_upwards [hs] with x hx
    have hmem : ∀ᵐ y ∂K x, y ∈ s ↔ x ∈ s := hx.mono fun y hy => by
      rw [← hA]
      change read y ∈ A ↔ read x ∈ A
      rw [hy]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
      exact integral_congr_ae (hmem.mono fun y hy => (Set.indicator_of_mem (hy.mpr hxs) _).symm)
    · rw [Set.indicator_of_notMem hxs, ← integral_zero X ℝ]
      exact integral_congr_ae
        (hmem.mono fun y hy => (Set.indicator_of_notMem (mt hy.mp hxs) _).symm)
  exact (@integral_congr_ae X ℝ _ _ mX μ _ _ hcongr).trans
    (@integral_stationary X mX μ _ K _ hK _ (hfi.indicator hsm'))

/-- The law of two independent draws from the same sampled kernel row. -/
@[expose] noncomputable def kernelPair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) [IsMarkovKernel K] : Measure (Y × Y) :=
  (K ×ₖ K) ∘ₘ μ

theorem kernelPair_map_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) [IsMarkovKernel K] :
    (kernelPair μ K).map Prod.fst = K ∘ₘ μ := by
  rw [kernelPair, Measure.map_comp _ _ measurable_fst]
  have he : (K ×ₖ K).map Prod.fst = K := by
    ext a E hE
    rw [Kernel.map_apply _ measurable_fst, Kernel.prod_apply, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [he]

theorem kernelPair_map_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) [IsMarkovKernel K] :
    (kernelPair μ K).map Prod.snd = K ∘ₘ μ := by
  rw [kernelPair, Measure.map_comp _ _ measurable_snd]
  have he : (K ×ₖ K).map Prod.snd = K := by
    ext a E hE
    rw [Kernel.map_apply _ measurable_snd, Kernel.prod_apply, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [he]

/-- Integrated conditional variance equals half the squared difference in the conditional pair. -/
theorem integral_condVar_eq_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {read : X → Y} (hr : Measurable read)
    (K : Kernel X X) [IsMarkovKernel K]
    (hK : K ∘ₘ μ = μ) (Kread : Kernel Y X) (he : ∀ x, K x = Kread (read x))
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, read y = read x)
    {f : X → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 μ) :
    (∫ x, condVar (MeasurableSpace.comap read inferInstance) f μ x ∂μ) =
      (∫ p, (f p.1 - f p.2) ^ 2 ∂kernelPair μ K) / 2 := by
  have h₁ := h₂.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hrow : ∀ᵐ x ∂μ, MemLp f 2 (K x) := by
    have hi : Integrable (fun y => f y ^ 2) (K ∘ₘ μ) := hK.symm ▸ h₂.integrable_sq
    exact (Measure.ae_integrable_of_integrable_comp hi).mono fun _ h =>
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h
  have hmean := condExp_eq_kernel hr K hK Kread he hs hf h₁
  have hsq := condExp_eq_kernel hr K hK Kread he hs (hf.pow_const 2) h₂.integrable_sq
  have hvar : ∀ᵐ x ∂μ, condVar (MeasurableSpace.comap read inferInstance) f μ x =
      variance f (K x) := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hr.comap_le h₂, hmean, hsq, hrow]
      with x hv hm hq hx
    rw [variance_eq_sub hx, hv]
    simp only [Pi.sub_apply, Pi.pow_apply] at *
    rw [hm, hq]
    rfl
  have hp₁ := h₂.comp_measurePreserving
    (⟨measurable_fst, (kernelPair_map_fst μ K).trans hK⟩ :
      MeasurePreserving Prod.fst (kernelPair μ K) μ)
  have hp₂ := h₂.comp_measurePreserving
    (⟨measurable_snd, (kernelPair_map_snd μ K).trans hK⟩ :
      MeasurePreserving Prod.snd (kernelPair μ K) μ)
  have hdiff : Integrable (fun p : X × X => (f p.1 - f p.2) ^ 2) (kernelPair μ K) :=
    (hp₁.sub hp₂).integrable_sq
  have hint := Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ)
    (η := K ×ₖ K) hdiff
  rw [integral_congr_ae hvar]
  have heq : (fun x => ∫ p : X × X, (f p.1 - f p.2) ^ 2 ∂(K ×ₖ K) x) =ᵐ[μ]
      fun x => 2 * variance f (K x) := hrow.mono fun x hx => by
    simpa only [Kernel.prod_apply] using integral_sq_sub_prod (K x) hx
  change (∫ p : X × X, (f p.1 - f p.2) ^ 2 ∂kernelPair μ K) =
    (∫ x, ∫ p : X × X, (f p.1 - f p.2) ^ 2 ∂(K ×ₖ K) x ∂μ) at hint
  rw [hint, integral_congr_ae heq, integral_const_mul]
  ring

end SigmaModel.GapResamplePair

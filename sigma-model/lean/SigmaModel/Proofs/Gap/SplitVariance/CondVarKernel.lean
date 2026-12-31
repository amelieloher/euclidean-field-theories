module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional variance as the variance under a resampling kernel, for `GapSplitVariance`

A kernel which leaves the law invariant, depends only on an observation and stays on its fibres
is a version of the conditional law given that observation (P2:L6117, L6133).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapSplitVariance

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {read : Ω → Y} (K : Kernel Ω Ω) [IsMarkovKernel K]
  (Kread : Kernel Y Ω)

omit [IsMarkovKernel K] in
private theorem condExp_ae_eq_integral (hr : Measurable read) (hK : K ∘ₘ μ = μ)
    (he : ∀ x, K x = Kread (read x)) (hs : ∀ x, ∀ᵐ y ∂K x, read y = read x)
    {g : Ω → ℝ} (hg : Measurable g) (hgi : Integrable g μ) :
    (fun x => ∫ y, g y ∂K x) =ᵐ[μ] μ[g | MeasurableSpace.comap read inferInstance] := by
  let m := MeasurableSpace.comap read inferInstance
  have hm : m ≤ mΩ := hr.comap_le
  have hmeas : StronglyMeasurable[m] fun x => ∫ y, g y ∂K x := by
    have hread : Measurable[m] read := measurable_iff_comap_le.mpr le_rfl
    have h : StronglyMeasurable fun u => ∫ y, g y ∂Kread u :=
      hg.stronglyMeasurable.integral_kernel
    simpa only [he, Function.comp_def] using h.comp_measurable hread
  have hcomp : ∀ h : Ω → ℝ, Integrable h μ → (∫ x, ∫ y, h y ∂K x ∂μ) = ∫ x, h x ∂μ := by
    intro h hh
    have hk : (K ∘ₖ Kernel.const Unit μ) () = μ := hK
    exact (Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ) (η := K)
      (hk.symm ▸ hh)).symm.trans (by rw [hk])
  have hint : Integrable (fun x => ∫ y, g y ∂K x) μ := by
    have hi : Integrable g (K ∘ₘ μ) := hK.symm ▸ hgi
    exact (Measure.integrable_integral_norm_of_integrable_comp hi).mono
      (hmeas.mono hm).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_integral_le_integral_norm _).trans (le_abs_self _))
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hgi (fun _ _ _ => hint.integrableOn)
    (fun s hsm _ => ?_) hmeas.aestronglyMeasurable
  have hsΩ : MeasurableSet[mΩ] s := hm s hsm
  rw [← integral_indicator hsΩ, ← integral_indicator hsΩ, ← hcomp _ (hgi.indicator hsΩ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  obtain ⟨A, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hsm
  have hmem : ∀ᵐ y ∂K x, y ∈ read ⁻¹' A ↔ x ∈ read ⁻¹' A :=
    (hs x).mono fun y hy => by rw [Set.mem_preimage, Set.mem_preimage, hy]
  by_cases hx : x ∈ read ⁻¹' A
  · rw [Set.indicator_of_mem hx]
    exact integral_congr_ae (hmem.mono fun y hy => (Set.indicator_of_mem (hy.mpr hx) _).symm)
  · rw [Set.indicator_of_notMem hx, ← integral_zero Ω ℝ]
    exact integral_congr_ae
      (hmem.mono fun y hy => (Set.indicator_of_notMem (mt hy.mp hx) _).symm)

/-- The conditional variance given an observation is the variance under a resampling kernel. -/
theorem condVar_ae_eq_variance_kernel (hr : Measurable read) (hK : K ∘ₘ μ = μ)
    (he : ∀ x, K x = Kread (read x)) (hs : ∀ x, ∀ᵐ y ∂K x, read y = read x)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    condVar (MeasurableSpace.comap read inferInstance) f μ =ᵐ[μ] fun x => variance f (K x) := by
  obtain ⟨g, hg, hfg⟩ : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[μ] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have h₂ : MemLp g 2 μ := hf.ae_eq hfg
  have hrows : ∀ᵐ x ∂μ, f =ᵐ[K x] g :=
    Measure.ae_ae_of_ae_comp (κ := K) (μ := μ) (p := fun y => f y = g y) (hK.symm ▸ hfg)
  have hrow : ∀ᵐ x ∂μ, MemLp g 2 (K x) := by
    have hi : Integrable (fun y => g y ^ 2) (K ∘ₘ μ) := hK.symm ▸ h₂.integrable_sq
    exact (Measure.ae_integrable_of_integrable_comp hi).mono fun _ h =>
      (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr h
  filter_upwards [condVar_congr_ae (m := MeasurableSpace.comap read inferInstance) hfg,
    condVar_ae_eq_condExp_sq_sub_sq_condExp hr.comap_le h₂,
    condExp_ae_eq_integral K Kread hr hK he hs hg (h₂.integrable one_le_two),
    condExp_ae_eq_integral K Kread hr hK he hs (hg.pow_const 2) h₂.integrable_sq,
    hrows, hrow] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, variance_congr h5, variance_eq_sub h6]
  simp only [Pi.sub_apply, Pi.pow_apply] at *
  have h4' : (∫ y, g y ^ 2 ∂K x) =
      (μ[g ^ 2 | MeasurableSpace.comap read inferInstance]) x := h4
  rw [← h3, ← h4']

end SigmaModel.GapSplitVariance

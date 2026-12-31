module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Reading a retained law as a joint law, P2:L4633–4646
The first projection of the retained law is the supplied parameter. A conditional
redraw after a projection preserves the original joint law.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalForwardStage

theorem map_bind_pair {A Z B : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace B] {μ : Measure A} [SFinite μ] {L : A → Measure Z}
    (hL : AEMeasurable L μ) {v : Z → A} {q : Z → B} (hv : Measurable v) (hq : Measurable q)
    (K : Kernel A B) [IsSFiniteKernel K]
    (h : ∀ᵐ a ∂μ, (∀ᵐ z ∂L a, v z = a) ∧ (L a).map q = K a) :
    (μ.bind L).map (fun z => (v z,q z)) = μ ⊗ₘ K := by
  ext T hT
  rw [Measure.map_apply (hv.prodMk hq) hT, Measure.bind_apply ((hv.prodMk hq) hT) hL,
    Measure.compProd_apply hT]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  rw [← ha.2, Measure.map_apply hq (measurable_prodMk_left hT)]
  apply measure_congr
  filter_upwards [ha.1] with z hz
  change ((v z,q z) ∈ T) = ((a,q z) ∈ T)
  rw [hz]

theorem ae_map_bind_fibre {A Z B : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace B] [MeasurableSingletonClass B] (μ : Measure A) {L : A → Measure Z}
    (hL : AEMeasurable L μ) (v : Z → B) (hv : Measurable v) (b : B)
    (h : ∀ᵐ a ∂μ, ∀ᵐ z ∂L a, v z = b) :
    ∀ᵐ z ∂μ.bind L, v z = b := by
  rw [ae_iff]
  change (μ.bind L) (v ⁻¹' {b}ᶜ) = 0
  rw [Measure.bind_apply (hv (measurableSet_singleton b).compl) hL]
  have h' : (fun a => L a (v ⁻¹' {b}ᶜ)) =ᵐ[μ] fun _ => 0 :=
    h.mono fun a ha => ae_iff.mp ha
  rw [lintegral_congr_ae h', lintegral_zero]

theorem redraw_jointLaw {A B V U : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] [MeasurableSpace U]
    (μ : Measure A) [SFinite μ] (ν : Measure U) [SFinite ν]
    (K : Kernel A V) [IsSFiniteKernel K] (Q : Kernel B V) [IsSFiniteKernel Q]
    (p : V → B) (hp : Measurable p) (F : B × U → V) (hF : Measurable F)
    (h : ∀ᵐ a ∂μ, K a = Q ∘ₘ (K a).map p)
    (hmap : ∀ v, ν.map (fun u => F (p v,u)) = Q (p v)) :
    (((μ ⊗ₘ K).map (fun z => (z.1,p z.2))).prod ν).map
      (fun z => (z.1.1,F (z.1.2,z.2))) = μ ⊗ₘ K := by
  let f : (A × B) × U → A × V := fun z => (z.1.1,F (z.1.2,z.2))
  have hf : Measurable f :=
    measurable_fst.fst.prodMk (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hg : Measurable (fun z : A × V => (z.1,p z.2)) :=
    measurable_fst.prodMk (hp.comp measurable_snd)
  ext T hT
  rw [Measure.map_apply hf hT, Measure.prod_apply (hf hT)]
  have hm : Measurable (fun a : A × B => ν (Prod.mk a ⁻¹' (f ⁻¹' T))) :=
    Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ ν) (hf hT)
  have hm' : Measurable (fun a : A × V => ν (Prod.mk (a.1,p a.2) ⁻¹' (f ⁻¹' T))) :=
    hm.comp hg
  rw [lintegral_map hm hg, Measure.lintegral_compProd hm', Measure.compProd_apply hT]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  symm
  conv_lhs => rw [ha, Measure.bind_apply (measurable_prodMk_left hT) (Kernel.aemeasurable _),
    lintegral_map ((Kernel.measurable_coe Q (measurable_prodMk_left hT))) hp]
  apply lintegral_congr
  intro v
  have hfv : Measurable fun u => F (p v,u) := hF.comp measurable_prodMk_left
  rw [← hmap v, Measure.map_apply hfv (measurable_prodMk_left hT)]
  rfl

end SigmaModel.CalForwardStage

module

public import SigmaModel.Proofs.Prob.Sampler.IndependentPosterior
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Independent sample disintegration, P2:L4604

Disintegrate a finite family of samplers with separate boundary parameters and a
common conditioning variable.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalSamplingPosterior

/-- The kernel of a finite independent family of Markov kernels. -/
@[expose] noncomputable def piMarkov {A I : Type*} [MeasurableSpace A] [Fintype I]
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (P : ∀ i, Kernel A (Y i)) [∀ i, IsMarkovKernel (P i)] : Kernel A (∀ i, Y i) where
  toFun a := Measure.pi fun i => P i a
  measurable' := by
    apply Measure.measurable_measure.mpr
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => Measurable fun a => (Measure.pi fun i => P i a) s)
      generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
    · simp only [measure_empty, measurable_const]
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := hs
      have hm i : MeasurableSet (t i) := ht i (Set.mem_univ i)
      simp only [Measure.pi_pi]
      exact Finset.measurable_prod _ fun i _ => (P i).measurable_coe (hm i)
    · intro s hs ih
      simp only [measure_compl hs (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    · intro s hd hs ih
      simp only [measure_iUnion hd hs]
      exact Measurable.tsum ih

@[simp]
theorem piMarkov_apply {A I : Type*} [MeasurableSpace A] [Fintype I]
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (P : ∀ i, Kernel A (Y i)) [∀ i, IsMarkovKernel (P i)] (a : A) :
    piMarkov P a = Measure.pi fun i => P i a := rfl

instance {A I : Type*} [MeasurableSpace A] [Fintype I]
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (P : ∀ i, Kernel A (Y i)) [∀ i, IsMarkovKernel (P i)] :
    IsMarkovKernel (piMarkov P) := ⟨fun a => by rw [piMarkov_apply]; infer_instance⟩

section Samples

variable {A U Y : Type*} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace Y]

/-- Joint law of a measurable sample and its seed for each boundary parameter. -/
@[expose] noncomputable def sampleGraph (μ : Measure U) [IsProbabilityMeasure μ]
    (f : A × U → Y) (hf : Measurable f) : Kernel A (Y × U) where
  toFun a := μ.map fun u => (f (a,u), u)
  measurable' := Measure.measurable_measure.mpr fun s hs => by
    have hm : Measurable (fun z : A × U => (f z,z.2)) := hf.prodMk measurable_snd
    have he (a : A) : (μ.map (fun u => (f (a,u), u))) s =
        μ (Prod.mk a ⁻¹' ((fun z : A × U => (f z,z.2)) ⁻¹' s)) :=
      Measure.map_apply (hm.comp measurable_prodMk_left) hs
    simpa only [he] using (measurable_measure_prodMk_left (ν := μ) (hm hs))

@[simp]
theorem sampleGraph_apply (μ : Measure U) [IsProbabilityMeasure μ]
    (f : A × U → Y) (hf : Measurable f) (a : A) :
    sampleGraph μ f hf a = μ.map fun u => (f (a,u), u) := rfl

instance (μ : Measure U) [IsProbabilityMeasure μ] (f : A × U → Y) (hf : Measurable f) :
    IsMarkovKernel (sampleGraph μ f hf) :=
  ⟨fun a => by
    rw [sampleGraph_apply]
    have hm : Measurable (fun u => (f (a,u),u)) :=
      (hf.comp measurable_prodMk_left).prodMk measurable_id
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

end Samples

section Family

variable {I : Type} [Fintype I] {B Y U : I → Type}
  [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSpace (Y i)]
  [∀ i, MeasurableSpace (U i)] [∀ i, StandardBorelSpace (U i)] [∀ i, Nonempty (U i)]
  [∀ i, MeasurableSpace.CountableOrCountablyGenerated (B i) (Y i)]
  (μ : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (μ i)]
  (f : ∀ i, B i × U i → Y i) (hf : ∀ i, Measurable (f i))

/-- Integration over independent seeds by first observing the sample at each coordinate,
then drawing the seed from its posterior at the given boundary and sample. -/
theorem lintegral_independent_samples (b : ∀ i, B i)
    {g : (∀ i, Y i) × (∀ i, U i) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u, g ((fun i => f i (b i,u i)),u) ∂Measure.pi μ) =
      ∫⁻ v, ∫⁻ u, g (v,u)
        ∂(Measure.pi fun i => (sampleGraph (μ i) (f i) (hf i)).condKernel (b i,v i))
        ∂(Measure.pi fun i => (sampleGraph (μ i) (f i) (hf i)).fst (b i)) := by
  let G i := sampleGraph (μ i) (f i) (hf i)
  let P₀ (i : I) : Kernel Unit (Y i) := Kernel.const _ ((G i).fst (b i))
  let Q₀ (i : I) : Kernel (Unit × (Y i)) (U i) :=
    (G i).condKernel.comap (fun z => (b i,z.2)) (measurable_const.prodMk measurable_snd)
  let P := piMarkov P₀
  let Q : Kernel (Unit × (∀ i, Y i)) (∀ i, U i) :=
    piMarkov fun i => (Q₀ i).comap (fun z => (z.1,z.2 i))
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hpiece i : (P₀ i ⊗ₖ Q₀ i) () = G i (b i) := by
    rw [← Kernel.disintegrate (κCond := (G i).condKernel) (G i)]
    ext s hs
    rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs]
    rfl
  have hjoint := ProbIndependentPosterior.proof Unit I Y U P₀ Q₀ P Q
    (fun _ => rfl) (fun _ _ => rfl) ()
  simp only [hpiece] at hjoint
  let pair : (∀ i, U i) → (∀ i, Y i × U i) := fun u i => (f i (b i,u i),u i)
  let split : (∀ i, Y i × U i) → (∀ i, Y i) × (∀ i, U i) :=
    fun v => ((fun i => (v i).1),fun i => (v i).2)
  have hcoord i : Measurable (fun u => (f i (b i,u),u)) :=
    ((hf i).comp measurable_prodMk_left).prodMk measurable_id
  have hp : Measurable pair := Measurable.of_eval fun i =>
    (hcoord i).comp (measurable_pi_apply i)
  have hs : Measurable split :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hmap : (Measure.pi μ).map pair = Measure.pi fun i => G i (b i) := by
    have (i : I) : SigmaFinite ((μ i).map fun u => (f i (b i,u),u)) := by
      rw [← sampleGraph_apply (μ i) (f i) (hf i) (b i)]
      infer_instance
    exact Measure.pi_map_pi (fun i => (hcoord i).aemeasurable)
  have h := congrArg (fun ν => ∫⁻ z, g z ∂ν) hjoint
  rw [Kernel.lintegral_compProd _ _ _ hg] at h
  rw [show (fun v : ∀ i, Y i × U i => (_, _)) = split from rfl, ← hmap,
    lintegral_map hg hs] at h
  change _ = ∫⁻ z, (g ∘ split) z ∂(Measure.pi μ).map pair at h
  rw [lintegral_map (hg.comp hs) hp] at h
  exact h.symm

/-- A posterior redraw of the seeds preserves the joint law with their observed samples. -/
theorem lintegral_redraw_independent (b : ∀ i, B i)
    {g : (∀ i, Y i) × (∀ i, U i) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u, g ((fun i => f i (b i,u i)),u) ∂Measure.pi μ) =
      ∫⁻ u, ∫⁻ v, g ((fun i => f i (b i,u i)),v)
        ∂(Measure.pi fun i =>
          (sampleGraph (μ i) (f i) (hf i)).condKernel (b i,f i (b i,u i))) ∂Measure.pi μ := by
  let p : (∀ i, U i) → (∀ i, Y i) := fun u i => f i (b i,u i)
  have hm i : Measurable (fun u => f i (b i,u)) := (hf i).comp measurable_prodMk_left
  have hp : Measurable p := Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  let G i := sampleGraph (μ i) (f i) (hf i)
  have hmap i : (μ i).map (fun u => f i (b i,u)) = (G i).fst (b i) := by
    have hpair : Measurable (fun u => (f i (b i,u),u)) :=
      (hm i).prodMk measurable_id
    rw [Kernel.fst_apply, sampleGraph_apply, Measure.map_map measurable_fst hpair]
    rfl
  have (i : I) : SigmaFinite ((μ i).map (fun u => f i (b i,u))) := by
    rw [hmap]
    infer_instance
  have hprod : (Measure.pi μ).map p = Measure.pi fun i => (G i).fst (b i) := by
    rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
    exact congrArg Measure.pi (funext hmap)
  let P : Kernel (∀ i, Y i) (∀ i, U i) := piMarkov fun i =>
    (G i).condKernel.comap (fun v => (b i,v i)) (measurable_const.prodMk (measurable_pi_apply i))
  have htest : Measurable (fun v => ∫⁻ u, g (v,u) ∂P v) := hg.lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ v, ∫⁻ u, g (v,u) ∂P v ∂(Measure.pi μ).map p := by
      rw [hprod]
      exact lintegral_independent_samples μ f hf b hg
    _ = _ := lintegral_map htest hp

end Family

section TwoStages

variable {U V Y Z : Type*} [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure U} {ν : Measure V} [SFinite ν]
  {a : U → Y} {b : Y × V → Z}
  {P : Kernel Y U} [IsSFiniteKernel P] {Q : Kernel (Y × Z) V} [IsSFiniteKernel Q]

/-- Successive posterior redraws preserve the two-stage joint law when the second stage
depends on the first through its observed output. -/
theorem lintegral_redraw_two_stage (hb : Measurable b)
    (hP : ∀ g : Y × U → ℝ≥0∞, Measurable g →
      (∫⁻ u, g (a u,u) ∂μ) = ∫⁻ u, ∫⁻ u', g (a u,u') ∂P (a u) ∂μ)
    (hQ : ∀ y (g : Z × V → ℝ≥0∞), Measurable g →
      (∫⁻ v, g (b (y,v),v) ∂ν) =
        ∫⁻ v, ∫⁻ v', g (b (y,v),v') ∂Q (y,b (y,v)) ∂ν)
    {g : (Y × Z) × (U × V) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u, ∫⁻ v, g ((a u,b (a u,v)),(u,v)) ∂ν ∂μ) =
      ∫⁻ u, ∫⁻ v, ∫⁻ u', ∫⁻ v',
        g ((a u,b (a u,v)),(u',v')) ∂Q (a u,b (a u,v)) ∂P (a u) ∂ν ∂μ := by
  let F (z : (Y × U) × V) := g ((z.1.1,b (z.1.1,z.2)),(z.1.2,z.2))
  have hF : Measurable F :=
    hg.comp ((measurable_fst.fst.prodMk
      (hb.comp (measurable_fst.fst.prodMk measurable_snd))).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  calc
    _ = ∫⁻ u, ∫⁻ u', ∫⁻ v, F ((a u,u'),v) ∂ν ∂P (a u) ∂μ :=
      hP _ hF.lintegral_prod_right'
    _ = ∫⁻ u, ∫⁻ u', ∫⁻ v, ∫⁻ v',
        g ((a u,b (a u,v)),(u',v')) ∂Q (a u,b (a u,v)) ∂ν ∂P (a u) ∂μ := by
      apply lintegral_congr fun u => lintegral_congr fun u' => ?_
      exact hQ (a u) _
        (hg.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)))
    _ = _ := by
      apply lintegral_congr fun u => ?_
      let e : U × V → Y × Z := fun z => (a u, b (a u,z.2))
      have he : Measurable e :=
        measurable_const.prodMk (hb.comp (measurable_const.prodMk measurable_snd))
      let q := Q.comap e he
      have hm : Measurable (fun z : (U × V) × V => g (e z.1,(z.1.1,z.2))) :=
        hg.comp ((he.comp measurable_fst).prodMk (measurable_fst.fst.prodMk measurable_snd))
      exact lintegral_lintegral_swap (μ := P (a u)) (ν := ν)
        (hm.lintegral_kernel_prod_right' (κ := q)).aemeasurable

end TwoStages

end SigmaModel.CalSamplingPosterior

module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Lifting a coupling of two image laws to a coupling of the laws

General lemma for `TiltInitialCoupling` (P2:L5624: each run retains its observable and draws the
remaining variables from its own conditional law). Given a coupling `π'` of the laws of `f` under
`μ` and of `g` under `ν`, there is a coupling of `μ` and `ν` under which the pair `(f, g)` has
the law `π'`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltInitialCoupling

variable {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace V] [StandardBorelSpace V]

/-- The conditional law of a variable given the value of `f`: it restores the law from the law
of `f`, and it is carried by the fibre. -/
private theorem exists_fibre_kernel (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → V}
    (hf : Measurable f) :
    ∃ κ : Kernel V Ω, IsMarkovKernel κ ∧ κ ∘ₘ (μ.map f) = μ ∧
      ∀ᵐ v ∂(μ.map f), ∀ᵐ ω ∂κ v, f ω = v := by
  have hm : Measurable fun ω => (f ω, ω) := hf.prodMk measurable_id
  set ρ : Measure (V × Ω) := μ.map fun ω => (f ω, ω) with hρ
  have hfst : ρ.fst = μ.map f := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hm]
    rfl
  have hsnd : ρ.snd = μ := by
    rw [Measure.snd, hρ, Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  refine ⟨ρ.condKernel, inferInstance, ?_, ?_⟩
  · rw [← hfst, ← Measure.snd_compProd, hdis, hsnd]
  · have hset : MeasurableSet {p : V × Ω | f p.2 = p.1} :=
      measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    have h : ∀ᵐ p ∂ρ, f p.2 = p.1 := by
      rw [hρ, ae_map_iff hm.aemeasurable hset]
      exact ae_of_all _ fun _ => rfl
    rw [← hdis] at h
    rw [← hfst]
    exact Measure.ae_ae_of_ae_compProd h

/-- A coupling of the laws of `f` and of `g` lifts to a coupling of the two laws. -/
theorem exists_coupling_lift {Ω' W : Type*} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [Nonempty Ω'] [MeasurableSpace W] [StandardBorelSpace W]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
    {f : Ω → V} {g : Ω' → W} (hf : Measurable f) (hg : Measurable g) (π' : Measure (V × W))
    (h : Bg.IsCoupling (μ.map f) (ν.map g) π') :
    ∃ π : Measure (Ω × Ω'), Bg.IsCoupling μ ν π ∧ π.map (Prod.map f g) = π' := by
  obtain ⟨κ, hκ, hκμ, hκf⟩ := exists_fibre_kernel μ hf
  obtain ⟨η, hη, hην, hηg⟩ := exists_fibre_kernel ν hg
  set ξ : Kernel (V × W) (Ω × Ω') := κ ∥ₖ η with hξ
  have happ : ∀ p : V × W, ξ p = (κ p.1).prod (η p.2) := fun p => by
    rw [hξ, Kernel.parallelComp_apply]
  refine ⟨ξ ∘ₘ π', ⟨?_, ?_⟩, ?_⟩
  · refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply measurable_fst hS,
      Measure.bind_apply (measurable_fst hS) ξ.measurable.aemeasurable]
    have e : ∀ p : V × W, ξ p (Prod.fst ⁻¹' S) = κ p.1 S := fun p => by
      rw [happ, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    simp_rw [e]
    conv_rhs => rw [← hκμ, Measure.bind_apply hS κ.measurable.aemeasurable, ← h.1]
    exact (lintegral_map (κ.measurable_coe hS) measurable_fst).symm
  · refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply measurable_snd hS,
      Measure.bind_apply (measurable_snd hS) ξ.measurable.aemeasurable]
    have e : ∀ p : V × W, ξ p (Prod.snd ⁻¹' S) = η p.2 S := fun p => by
      rw [happ, ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
    simp_rw [e]
    conv_rhs => rw [← hην, Measure.bind_apply hS η.measurable.aemeasurable, ← h.2]
    exact (lintegral_map (η.measurable_coe hS) measurable_snd).symm
  · refine Measure.ext fun S hS => ?_
    have hm : Measurable (Prod.map f g) := hf.prodMap hg
    rw [Measure.map_apply hm hS, Measure.bind_apply (hm hS) ξ.measurable.aemeasurable]
    have h1 : ∀ᵐ p ∂π', ∀ᵐ ω ∂κ p.1, f ω = p.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [h.1]; exact hκf)
    have h2 : ∀ᵐ p ∂π', ∀ᵐ ω ∂η p.2, g ω = p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (by rw [h.2]; exact hηg)
    have e : ∀ᵐ p ∂π', ξ p (Prod.map f g ⁻¹' S) = S.indicator 1 p := by
      filter_upwards [h1, h2] with p hp hq
      have hpq : ∀ᵐ z ∂ξ p, Prod.map f g z = p := by
        rw [happ]
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
          Measure.quasiMeasurePreserving_snd.ae hq] with z a b
        exact Prod.ext a b
      have : IsProbabilityMeasure (ξ p) := by rw [happ]; infer_instance
      by_cases hmem : p ∈ S
      · rw [Set.indicator_of_mem hmem, Pi.one_apply]
        refine (prob_compl_eq_zero_iff (hm hS)).mp ?_
        refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hpq)
        exact fun hc => hz (show Prod.map f g z ∈ S from hc ▸ hmem)
      · rw [Set.indicator_of_notMem hmem]
        refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hpq)
        exact fun hc => hmem (hc ▸ hz)
    rw [lintegral_congr_ae e, lintegral_indicator_one hS]

end SigmaModel.TiltInitialCoupling

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Reindexing of product laws

For the seeds of the composition over the levels (`CalForwardCompose`, P2:L4642–4649): reading a
product of copies of one probability law at distinct indices gives the product law. This contains
marginals, the mixing of shared and fresh seeds, and the independence of requests with disjoint
shared regions. Also a kernel built from independent noise.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalForwardCompose

/-- A product of copies of a probability law, read at distinct indices, is the product law. -/
theorem measurePreserving_pi_comp_injective {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (σ : ι → κ)
    (hσ : Function.Injective σ) :
    MeasurePreserving (fun f : κ → α => fun i => f (σ i)) (Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable (fun f : κ → α => fun i => f (σ i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  classical
  rw [Measure.map_apply hm (.univ_pi ht)]
  let T : κ → Set α := fun k => if h : ∃ i, σ i = k then t h.choose else Set.univ
  have hT : ∀ i, T (σ i) = t i := by
    intro i
    have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
    change (if h : ∃ i', σ i' = σ i then t h.choose else Set.univ) = t i
    rw [dite_eq_left h, hσ h.choose_spec]
  have hpre : (fun f : κ → α => fun i => f (σ i)) ⁻¹' Set.univ.pi t = Set.univ.pi T := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h k
      by_cases hk : ∃ i, σ i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hT]
        exact h i
      · simp only [T, dite_eq_right hk, Set.mem_univ]
    · intro h i
      rw [← hT]
      exact h (σ i)
  rw [hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective σ hσ (fun i => μ (t i)) (fun k => μ (T k)) (fun k hk => ?_)
    (fun i => by rw [hT])
  have hk' : ¬ ∃ i, σ i = k := fun ⟨i, hi⟩ => hk ⟨i, hi⟩
  simp only [T, dite_eq_right hk', measure_univ]

/-- Independent noise added to an input, as a kernel. -/
noncomputable def noiseKernel {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Y] (ζ : Measure W) (G : X → W → Y) : Kernel X Y :=
  ((Kernel.id : Kernel X X) ×ₖ Kernel.const X ζ).map fun p => G p.1 p.2

section NoiseKernel

variable {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
  (ζ : Measure W) [IsProbabilityMeasure ζ] (G : X → W → Y)

theorem noiseKernel_apply (hG : Measurable fun p : X × W => G p.1 p.2) (x : X) :
    noiseKernel ζ G x = ζ.map (G x) := by
  rw [noiseKernel, Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hG measurable_prodMk_left]
  rfl

theorem isMarkovKernel_noiseKernel (hG : Measurable fun p : X × W => G p.1 p.2) :
    IsMarkovKernel (noiseKernel ζ G) := by
  refine ⟨fun x => ?_⟩
  rw [noiseKernel_apply ζ G hG]
  exact (Measure.isProbabilityMeasure_map_iff
    (hG.comp measurable_prodMk_left).aemeasurable).mpr inferInstance

theorem compProd_noiseKernel (hG : Measurable fun p : X × W => G p.1 p.2) (μ : Measure X)
    [IsFiniteMeasure μ] :
    μ ⊗ₘ noiseKernel ζ G = (μ.prod ζ).map fun p => (p.1, G p.1 p.2) := by
  have := isMarkovKernel_noiseKernel ζ G hG
  have hm : Measurable fun p : X × W => (p.1, G p.1 p.2) := measurable_fst.prodMk hG
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  refine lintegral_congr fun x => ?_
  rw [noiseKernel_apply ζ G hG, Measure.map_apply (f := G x) (hG.comp measurable_prodMk_left)
    (measurable_prodMk_left hs)]
  rfl

end NoiseKernel

end SigmaModel.CalForwardCompose

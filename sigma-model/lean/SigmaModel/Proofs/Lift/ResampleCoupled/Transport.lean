module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Transport of coupled Markov chains under measurable projections (L3826, L3844). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {E F V W : Type*} [MeasurableSpace E] [MeasurableSpace F]
  [MeasurableSpace V] [MeasurableSpace W]

/-- A projection of a coupled transition composes with the projected starting law. -/
theorem map_compProd_of_map (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E V) [IsMarkovKernel κ] (η : Kernel F W) [IsMarkovKernel η]
    (f : E → F) (g : V → W) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, (κ x).map g = η (f x)) :
    (μ ⊗ₘ κ).map (fun z => (f z.1, g z.2)) = μ.map f ⊗ₘ η := by
  refine Measure.ext_of_lintegral _ fun Q hQ => ?_
  have hm : Measurable (fun z : E × V => (f z.1, g z.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  rw [lintegral_map hQ hm]
  have hQ' : Measurable (fun z : E × V => Q (f z.1, g z.2)) := hQ.comp hm
  rw [Measure.lintegral_compProd hQ', Measure.lintegral_compProd hQ,
    lintegral_map hQ.lintegral_kernel_prod_right' hf]
  refine lintegral_congr fun x => ?_
  have hx : Measurable (fun y : W => Q (f x, y)) :=
    hQ.comp (measurable_const.prodMk measurable_id)
  rw [← h x, lintegral_map hx hg]

/-- The previous state is unchanged by adjoining a Markov transition. -/
theorem map_fst_compProd (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E V) [IsMarkovKernel κ] : (μ ⊗ₘ κ).map Prod.fst = μ := by
  refine Measure.ext_of_lintegral _ fun Q hQ => ?_
  rw [lintegral_map hQ measurable_fst]
  have hQ' : Measurable (fun z : E × V => Q z.1) := hQ.comp measurable_fst
  rw [Measure.lintegral_compProd hQ']
  simp

end SigmaModel.ResampleCoupled

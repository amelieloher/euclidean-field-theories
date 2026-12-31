module

public import Mathlib.Probability.Kernel.Composition.Prod

/-! Parameter-dependent pushforward of a kernel for TiltNoiseCoupling (P2:L5597, L5670). -/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.TiltNoiseCoupling

/-- A jointly measurable map of the parameter and sample pushes a Markov kernel forward
in each fibre. -/
theorem exists_parameter_map_kernel {A X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel A X) [IsMarkovKernel K] {F : A × X → Y} (hF : Measurable F) :
    ∃ K' : Kernel A Y, IsMarkovKernel K' ∧
      ∀ a, K' a = (K a).map (fun x => F (a, x)) := by
  refine ⟨(Kernel.id.prod K).map F, Kernel.IsMarkovKernel.map _ hF, fun a => ?_⟩
  ext s hs
  have ha : Measurable (fun x => F (a, x)) := hF.comp measurable_prodMk_left
  rw [Kernel.map_apply _ hF, Measure.map_apply hF hs,
    Kernel.id_prod_apply' K a (hs.preimage hF), Measure.map_apply ha hs]
  rfl

end SigmaModel.TiltNoiseCoupling

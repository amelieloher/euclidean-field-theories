module

public import Mathlib.Probability.Independence.Basic

/-!
# Finite product projection for TiltSharedLaw (P2:L1825–1830, L5670)
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.TiltSharedLaw

/-- The projection of an independent finite product to distinct coordinates has product law. -/
theorem measurePreserving_pi_subfamily {I T : Type*} [Fintype I] [Fintype T]
    {A : I → Type*} [∀ i, MeasurableSpace (A i)] (μ : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (μ i)] {e : T → I} (he : Function.Injective e) :
    MeasurePreserving (fun x : ∀ i, A i => fun t => x (e t)) (Measure.pi μ)
      (Measure.pi fun t => μ (e t)) := by
  have hind := (iIndepFun_pi (μ := μ) (X := fun _ => id) fun _ => aemeasurable_id).precomp he
  have hmap := hind.map_fun_eq_pi_map fun t => (measurable_pi_apply (e t)).aemeasurable
  refine ⟨Measurable.of_eval fun t => measurable_pi_apply (e t), ?_⟩
  exact hmap.trans (congrArg Measure.pi (funext fun t => (measurePreserving_eval μ (e t)).map_eq))

end SigmaModel.TiltSharedLaw

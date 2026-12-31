module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation

/-! Joint-versus-product variation under changes of law and projections, L7340–L7343. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.TotalVariation

/-- Changing the underlying probability law costs at most three times its total variation
in the distance of a joint readout from the product of its own marginals. -/
theorem joint_prod_change {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Y} {g : X → Z} (hf : Measurable f) (hg : Measurable g) :
    tv (μ.map (fun x => (f x, g x))) ((μ.map f).prod (μ.map g)) ≤
      tv (ν.map (fun x => (f x, g x))) ((ν.map f).prod (ν.map g)) + 3 * tv μ ν := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let F := fun x => (f x, g x)
  calc
    _ ≤ tv (μ.map F) (ν.map F) + tv (ν.map F) ((μ.map f).prod (μ.map g)) :=
      triangle _ _ _
    _ ≤ tv μ ν + (tv (ν.map F) ((ν.map f).prod (ν.map g)) +
        tv ((ν.map f).prod (ν.map g)) ((μ.map f).prod (μ.map g))) :=
      add_le_add (map μ ν (hf.prodMk hg)) (triangle _ _ _)
    _ ≤ tv μ ν + (tv (ν.map F) ((ν.map f).prod (ν.map g)) +
        (tv ν μ + tv ν μ)) :=
      add_le_add le_rfl (add_le_add le_rfl
        ((prod _ _ _ _).trans (add_le_add (map ν μ hf) (map ν μ hg))))
    _ = _ := by rw [symm ν μ, ← two_mul]; ring

/-- Applying measurable maps separately to each component contracts the
distance of the joint law from the product of its marginals. -/
theorem joint_prod_map {X Y Z U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} {g : X → Z}
    {p : Y → U} {q : Z → V} (hf : Measurable f) (hg : Measurable g)
    (hp : Measurable p) (hq : Measurable q) :
    tv (μ.map (fun x => (p (f x), q (g x))))
      ((μ.map (p ∘ f)).prod (μ.map (q ∘ g))) ≤
      tv (μ.map (fun x => (f x, g x))) ((μ.map f).prod (μ.map g)) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  rw [← Measure.map_map hp hf, ← Measure.map_map hq hg,
    Measure.map_prod_map _ _ hp hq]
  change tv (μ.map (Prod.map p q ∘ fun x => (f x, g x))) _ ≤ _
  rw [← Measure.map_map (hp.prodMap hq) (hf.prodMk hg)]
  exact map _ _ (hp.prodMap hq)

end SigmaModel.Bg.TotalVariation

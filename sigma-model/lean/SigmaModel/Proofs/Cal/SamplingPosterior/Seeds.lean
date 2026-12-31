module

public import SigmaModel.Proofs.Cal.SamplingPosterior.Geometry

/-!
# Regrouping terminal seeds, P2:L4565, P2:L4604

The two side seeds are used first. The face seed is independent of them.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalSamplingPosterior

open Cal

abbrev SideSeed := Fin 2 → unitInterval
abbrev SideSeeds (R K : ℕ) := Grid R K → SideSeed
abbrev FaceSeeds (R K : ℕ) := Grid R K → unitInterval
abbrev Corners (R K n : ℕ) := Config (Grid R K) n

noncomputable def sideUniform : Measure SideSeed := Measure.pi fun _ => volume

instance : IsProbabilityMeasure sideUniform := by unfold sideUniform; infer_instance

@[expose] def joinSeed (z : SideSeed × unitInterval) : Fin 3 → unitInterval :=
  Fin.snoc z.1 z.2

theorem measurable_joinSeed : Measurable joinSeed := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [joinSeed, Fin.snoc_last] using
      (measurable_snd : Measurable (@Prod.snd SideSeed unitInterval))
  · simp only [joinSeed, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem map_joinSeed :
    (sideUniform.prod (volume : Measure unitInterval)).map joinSeed =
      Measure.pi fun _ => (volume : Measure unitInterval) := by
  symm
  apply Measure.pi_eq
  intro t ht
  have he : joinSeed ⁻¹' Set.univ.pi t =
      (Set.univ.pi fun i => t i.castSucc) ×ˢ t (Fin.last 2) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, joinSeed]
    constructor
    · intro h
      exact ⟨fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc,
        by simpa only [Fin.snoc_last] using h (Fin.last 2)⟩
    · rintro ⟨h, h'⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using h'
      · simpa only [Fin.snoc_castSucc] using h j
  rw [Measure.map_apply measurable_joinSeed (MeasurableSet.univ_pi ht), he,
    Measure.prod_prod, sideUniform, Measure.pi_pi]
  exact (Fin.prod_univ_castSucc (fun i => (volume : Measure unitInterval) (t i))).symm

variable {R K n : ℕ}

@[expose] def pack (c : Corners R K n) (z : SideSeeds R K × FaceSeeds R K) :
    Vertices R K n := fun y => (c y, joinSeed (z.1 y,z.2 y))

theorem measurable_pack :
    Measurable (fun z : Corners R K n × (SideSeeds R K × FaceSeeds R K) => pack z.1 z.2) :=
  Measurable.of_eval fun y => ((measurable_pi_apply y).comp measurable_fst).prodMk
    (measurable_joinSeed.comp
      (((measurable_pi_apply y).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply y).comp measurable_snd.snd)))

private theorem map_pairFields {I A B : Type*} [Fintype I] [MeasurableSpace A] [MeasurableSpace B]
    (μ : I → Measure A) (ν : I → Measure B) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun z i => (z.1 i, z.2 i)) =
      Measure.pi fun i => (μ i).prod (ν i) :=
  ((measurePreserving_arrowProdEquivProdArrow A B I μ ν).symm
    (MeasurableEquiv.arrowProdEquivProdArrow A B I)).map_eq

private theorem measurable_pairFields {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B] :
    Measurable (fun (z : (I → A) × (I → B)) i => (z.1 i,z.2 i)) :=
  (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm.measurable

/-- Pair the two independent seed families at each vertex, adding the fixed corner spin. -/
theorem map_pack [NeZero (R/K)] (c : Corners R K n)
    (μ : Grid R K → Measure SideSeed) (ν : Grid R K → Measure unitInterval)
    [∀ y, IsProbabilityMeasure (μ y)] [∀ y, IsProbabilityMeasure (ν y)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (pack c) =
      Measure.pi fun y => ((μ y).prod (ν y)).map (fun z => (c y,joinSeed z)) := by
  let f (y : Grid R K) (z : SideSeed × unitInterval) := (c y,joinSeed z)
  have hf y : Measurable (f y) := measurable_const.prodMk measurable_joinSeed
  have (y : Grid R K) : SigmaFinite (((μ y).prod (ν y)).map (f y)) := by
    have : IsProbabilityMeasure (((μ y).prod (ν y)).map (f y)) :=
      ⟨by rw [Measure.map_apply (hf y) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    infer_instance
  have hm : Measurable (fun (z : Grid R K → SideSeed × unitInterval) y => f y (z y)) :=
    Measurable.of_eval fun y => (hf y).comp (measurable_pi_apply y)
  rw [← Measure.pi_map_pi (fun y => (hf y).aemeasurable), ← map_pairFields μ ν,
    Measure.map_map hm measurable_pairFields]
  rfl

/-- The original vertex product expressed as the product of its three sampling stages. -/
theorem vertexProduct_pack [NeZero (R/K)] [IsProbabilityMeasure (sphUnif n)] :
    ((productUnif (Grid R K) n).prod
      ((Measure.pi fun _ : Grid R K => sideUniform).prod
        (Measure.pi fun _ : Grid R K => (volume : Measure unitInterval)))).map
      (fun z => pack z.1 z.2) = vertexProduct R K n := by
  let g (z : SideSeeds R K × FaceSeeds R K) (y : Grid R K) := joinSeed (z.1 y,z.2 y)
  have hg : Measurable g := (Measurable.of_eval fun y =>
    measurable_joinSeed.comp (measurable_pi_apply y)).comp measurable_pairFields
  have hm : ((Measure.pi fun _ : Grid R K => sideUniform).prod
      (Measure.pi fun _ : Grid R K => (volume : Measure unitInterval))).map g =
        Measure.pi fun _ : Grid R K => Measure.pi fun _ : Fin 3 =>
          (volume : Measure unitInterval) := by
    have hi : SigmaFinite ((sideUniform.prod (volume : Measure unitInterval)).map joinSeed) := by
      rw [map_joinSeed]
      infer_instance
    have hjoin : Measurable (fun (z : Grid R K → SideSeed × unitInterval) y =>
        joinSeed (z y)) := Measurable.of_eval fun y =>
      measurable_joinSeed.comp (measurable_pi_apply y)
    rw [show g = (fun z y => joinSeed (z y)) ∘ (fun z y => (z.1 y,z.2 y)) from rfl,
      ← Measure.map_map hjoin measurable_pairFields, map_pairFields,
      Measure.pi_map_pi (fun _ => measurable_joinSeed.aemeasurable)]
    simp only [map_joinSeed]
  have hpair : Measurable (fun (z : Corners R K n × (Grid R K → Fin 3 → unitInterval)) y =>
      (z.1 y,z.2 y)) := measurable_pairFields
  have : SFinite (productUnif (Grid R K) n) := by unfold productUnif; infer_instance
  have hmap := Measure.map_prod_map (productUnif (Grid R K) n)
    ((Measure.pi fun _ : Grid R K => sideUniform).prod
      (Measure.pi fun _ : Grid R K => (volume : Measure unitInterval))) measurable_id hg
  rw [Measure.map_id, hm] at hmap
  change Measure.map ((fun (z : Corners R K n × (Grid R K → Fin 3 → unitInterval)) y =>
    (z.1 y,z.2 y)) ∘ Prod.map id g) _ = _
  rw [← Measure.map_map hpair (measurable_id.prodMap hg), ← hmap]
  exact map_pairFields _ _

end SigmaModel.CalSamplingPosterior

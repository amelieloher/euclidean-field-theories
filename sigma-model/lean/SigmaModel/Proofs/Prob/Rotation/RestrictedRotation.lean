module

public import SigmaModel.Statements.Prob.Sphere
public import SigmaModel.Proofs.Prob.Rotation.ProductRestriction

/-! ProbRestrictedRotation: domination of independent restricted rotations with a
random initial configuration (P2:L6219–6223).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbRestrictedRotation.proof : ProbRestrictedRotation.Stmt := by
  classical
  intro A I O _ _ _ n hn μ _ η _ act v B hact hv _hB _hB0 hu
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif I n) := by
    unfold productUnif
    infer_instance
  have hle : (Measure.pi fun _ : I => normalize (η.restrict B)) ≤
      (η B)⁻¹ ^ Fintype.card I • Measure.pi fun _ : I => η := by
    rw [ProbRotation.pi_normalize_restrict, Finset.prod_const, Finset.card_univ]
    intro s
    simp only [Measure.smul_apply]
    gcongr
    exact Measure.restrict_le_self
  have hrow : ∀ q : Config I n, (Measure.pi fun _ : I => η).map (fun o i => act (o i, q i)) =
      productUnif I n := by
    intro q
    have hm : ∀ i : I, Measurable fun o => act (o, q i) := fun i =>
      hact.comp (measurable_id.prodMk measurable_const)
    have : ∀ i : I, SigmaFinite (η.map fun o => act (o, q i)) := fun i => by
      rw [hu]
      infer_instance
    rw [Measure.pi_map_pi (f := fun i o => act (o, q i)) fun i => (hm i).aemeasurable]
    simp only [hu, productUnif]
  have hf : Measurable fun z : A × (I → O) => (z.1, fun i => act (z.2 i, v z.1 i)) := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
    exact hact.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (hv.comp measurable_fst)))
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.smul_apply,
    Measure.prod_apply hs, smul_eq_mul, ← lintegral_const_mul _ (measurable_measure_prodMk_left hs)]
  refine lintegral_mono fun a => ?_
  have hg : Measurable fun o : I → O => fun i => act (o i, v a i) :=
    measurable_snd.comp (hf.comp measurable_prodMk_left)
  calc
    _ ≤ ((η B)⁻¹ ^ Fintype.card I • Measure.pi fun _ : I => η)
        (Prod.mk a ⁻¹' ((fun z : A × (I → O) => (z.1, fun i => act (z.2 i, v z.1 i))) ⁻¹' s)) :=
      hle _
    _ = (η B)⁻¹ ^ Fintype.card I * (Measure.pi fun _ : I => η).map
        (fun o i => act (o i, v a i)) (Prod.mk a ⁻¹' s) := by
      rw [Measure.map_apply hg (measurable_prodMk_left hs), Measure.smul_apply, smul_eq_mul]
      rfl
    _ = _ := by rw [hrow]

end SigmaModel

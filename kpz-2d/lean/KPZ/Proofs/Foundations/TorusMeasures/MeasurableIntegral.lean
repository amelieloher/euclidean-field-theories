module

public import KPZ.Statements.Foundations.TorusMeasures
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-! Bounded joint tests of setwise measurable families of signed measures (Section 6). -/

open MeasureTheory Filter Set
open scoped Topology

namespace KPZ.Foundations

private theorem measurable_signedSections {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : A → SignedMeasure B)
    (hν : ∀ S : Set B, MeasurableSet S → Measurable fun a => ν a S)
    {S : Set (A × B)} (hS : MeasurableSet S) :
    Measurable fun a => ν a (Prod.mk a ⁻¹' S) := by
  classical
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic S hS =>
    obtain ⟨U, hU, V, hV, rfl⟩ := hS
    simp only [mk_preimage_prod_right_eq_if, VectorMeasure.of_if, Set.indicator_apply]
    exact Measurable.ite hU (hν V hV) measurable_const
  | compl S hS ih =>
    simp_rw [preimage_compl, VectorMeasure.of_compl (measurable_prodMk_left hS)]
    exact (hν univ MeasurableSet.univ).sub ih
  | iUnion S hd hm ih =>
    have he (a : A) : ν a (Prod.mk a ⁻¹' ⋃ i, S i) =
        ∑' i, ν a (Prod.mk a ⁻¹' S i) := by
      rw [preimage_iUnion, VectorMeasure.of_disjoint_iUnion]
      exacts [fun i => measurable_prodMk_left (hm i), hd.mono fun _ _ h => h.preimage _]
    simpa only [he] using Measurable.tsum ih

private theorem measurable_signedSimple {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : A → SignedMeasure B)
    (hν : ∀ S : Set B, MeasurableSet S → Measurable fun a => ν a S)
    (g : SimpleFunc (A × B) ℝ) :
    Measurable fun a => integrateSigned (ν a) (fun b => g (a, b)) := by
  classical
  have he (a : A) :
      (fun b => g (a,b)) =
        ∑ y ∈ g.range, (Prod.mk a ⁻¹' (g ⁻¹' {y})).indicator (fun _ => y) := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (g (a,b))]
    · simp
    · intro y _ hy
      exact indicator_of_notMem (s := Prod.mk a ⁻¹' (g ⁻¹' {y}))
        (fun h => hy (mem_singleton_iff.mp h).symm) (fun _ => y)
    · exact fun h => (h (g.mem_range_self (a,b))).elim
  have hi (a : A) (y : ℝ) :
      MeasurableSet (Prod.mk a ⁻¹' (g ⁻¹' {y})) :=
    measurable_prodMk_left (g.measurableSet_fiber y)
  have he' (a : A) : integrateSigned (ν a) (fun b => g (a,b)) =
      ∑ y ∈ g.range, y * ν a (Prod.mk a ⁻¹' (g ⁻¹' {y})) := by
    dsimp [integrateSigned]
    let _ : IsFiniteMeasure (ν a).variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      infer_instance
    rw [he]
    rw [show (∑ y ∈ g.range, (Prod.mk a ⁻¹' (g ⁻¹' {y})).indicator (fun _ => y)) =
        (fun b => ∑ y ∈ g.range, (Prod.mk a ⁻¹' (g ⁻¹' {y})).indicator (fun _ => y) b)
      from funext fun _ => Finset.sum_apply _ _ _]
    rw [VectorMeasure.integral_finsetSum]
    · simp only [VectorMeasure.integral_indicator_const _ (hi _ _), ContinuousLinearMap.mul_apply']
    · intro y _
      exact (integrable_const y).indicator (hi _ _)
  simp_rw [he']
  exact Finset.measurable_sum _ fun y _ =>
    measurable_const.mul (measurable_signedSections ν hν (g.measurableSet_fiber y))

/-- Joint-test measurability for setwise measurable signed coefficients. -/
public theorem measurablePositionMeasureIntegral : MeasurablePositionMeasureIntegral.Stmt := by
  intro A _ n ν hν f hf hbound
  obtain ⟨M, hM⟩ := hbound
  let g := SimpleFunc.approxOn f hf univ 0 (mem_univ _)
  refine measurable_of_tendsto_metrizable (fun j => measurable_signedSimple ν hν (g j)) ?_
  apply tendsto_pi_nhds.mpr
  intro a
  let _ : IsFiniteMeasure (ν a).variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  apply VectorMeasure.tendsto_integral_of_dominated_convergence (bound := fun _ => M + M)
  · intro j
    exact ((g j).measurable.comp measurable_prodMk_left).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact Eventually.of_forall fun b =>
      (SimpleFunc.norm_approxOn_zero_le hf (mem_univ _) (a,b) j).trans
        (add_le_add (hM (a,b)) (hM (a,b)))
  · exact Eventually.of_forall fun b => SimpleFunc.tendsto_approxOn hf (mem_univ _)
      (by simp : f (a,b) ∈ closure univ)

end KPZ.Foundations

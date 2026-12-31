module

public import SigmaModel.Statements.Bg.Laws.CompactLaws

/-!
# Consistent finite marginals

The consistent limits in Paper 1, L7295–L7308, extend to a unique law.
-/

public section

open MeasureTheory Set

namespace SigmaModel.Bg

private theorem finiteMarginalsExtend {ι : Type*} [Countable ι] {n : ℕ}
    (spin : Sph n) (m : (I : Finset ι) → ProbabilityMeasure (Config I n))
    (hm : IsProjectiveMeasureFamily (α := fun _ : ι => Sph n)
      (fun I => (m I : Measure (Config I n)))) :
    ∃ μ : ProbabilityMeasure (Config ι n),
      IsProjectiveLimit (μ : Measure (Config ι n)) (fun I => (m I : Measure (Config I n))) := by
  classical
  let S (I : Finset ι) : Set (ProbabilityMeasure (Config ι n)) :=
    {μ | μ.map I.restrict = m I}
  have hclosed (I : Finset ι) : IsClosed (S I) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (I.continuous_restrict (A := fun _ => Sph n)))
      continuous_const
  have hsub {I J : Finset ι} (h : I ⊆ J) : S J ⊆ S I := by
    intro μ hμ
    have hJ : (μ : Measure (Config ι n)).map J.restrict = (m J : Measure (Config J n)) :=
      congrArg ProbabilityMeasure.toMeasure (show μ.map J.restrict = m J from hμ)
    apply ProbabilityMeasure.toMeasure_injective
    change (μ : Measure (Config ι n)).map I.restrict = (m I : Measure (Config I n))
    have hcomp := Finset.restrict₂_comp_restrict (π := fun _ : ι => Sph n) h
    have hm' := hm J I h
    change (m I : Measure (Config I n)) =
      (m J : Measure (Config J n)).map (Finset.restrict₂ (π := fun _ : ι => Sph n) h) at hm'
    rw [hm', ← hJ, Measure.map_map
      (Finset.continuous_restrict₂ (A := fun _ => Sph n) h).measurable
      (J.continuous_restrict (A := fun _ => Sph n)).measurable, hcomp]
  have hne (I : Finset ι) : (S I).Nonempty := by
    let extend (q : Config I n) : Config ι n := fun i => if h : i ∈ I then q ⟨i, h⟩ else spin
    have hc : Continuous extend := by
      refine continuous_pi fun i => ?_
      by_cases hi : i ∈ I
      · simpa [extend, hi] using
          (continuous_apply (⟨i, hi⟩ : I) : Continuous fun q : Config I n => q ⟨i, hi⟩)
      · simpa [extend, hi] using (continuous_const : Continuous fun _ : Config I n => spin)
    refine ⟨(m I).map extend, ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    change ((m I : Measure (Config I n)).map extend).map I.restrict = (m I : Measure (Config I n))
    rw [Measure.map_map (I.continuous_restrict (A := fun _ => Sph n)).measurable hc.measurable]
    have hid : I.restrict ∘ extend = id := by
      funext q i
      change (if h : i.val ∈ I then q ⟨i.val, h⟩ else spin) = q i
      exact dite_eq_left i.property
    rw [hid, Measure.map_id]
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun I J => ⟨I ∪ J, hsub Finset.subset_union_left, hsub Finset.subset_union_right⟩)
    hne (fun I => (hclosed I).isCompact) hclosed
  exact ⟨μ, fun I => congrArg ProbabilityMeasure.toMeasure (mem_iInter.mp hμ I)⟩

theorem ConsistentLaws.proof : ConsistentLaws.Stmt := by
  intro ι _ n hn m hm
  let spin : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by
    rw [Metric.mem_sphere, dist_zero_right]
    simp⟩
  obtain ⟨μ, hμ⟩ := finiteMarginalsExtend spin m hm
  exact ⟨μ, hμ, fun ν hν => ProbabilityMeasure.toMeasure_injective (hν.unique hμ)⟩

end SigmaModel.Bg

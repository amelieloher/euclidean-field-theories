module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import SigmaModel.Statements.Model.PlaneUnique

/-!
# Probability and uniqueness of the periodic plane limit

`PlaneProbability` and `PlaneUnique` concern the local limit of the normalised
torus laws in Paper 1, L203–L208 and L243–L246.

-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

theorem PlaneProbability.proof : PlaneProbability.Stmt := by
  intro n hn β μ hμ
  have (R : ℕ) : IsProbabilityMeasure (torusLaw β (R + 3) (R + 3) n) :=
    isProbabilityMeasure_torusLaw hn β _ _
  have ht : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ((μ Set.univ).toReal)) := by
    simpa [Measure.real] using hμ ∅ (1 : C(Config (∅ : Finset (Site 0 0)) n, ℝ))
  have hm := tendsto_nhds_unique ht tendsto_const_nhds
  rw [ENNReal.toReal_eq_one_iff] at hm
  exact ⟨hm⟩

theorem PlaneUnique.proof : PlaneUnique.Stmt := by
  intro n hn β μ ν hμ hν
  have := PlaneProbability.proof n hn β μ hμ
  have := PlaneProbability.proof n hn β ν hν
  have h (A : Finset (Site 0 0)) : μ.map A.restrict = ν.map A.restrict := by
    have hm := Finset.measurable_restrict (X := fun _ : Site 0 0 => Sph n) A
    have : IsProbabilityMeasure (μ.map A.restrict) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ν.map A.restrict) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have hf : Continuous (f : Config A n → ℝ) := f.continuous
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
      integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact tendsto_nhds_unique (hμ A ⟨f, hf⟩) (hν A ⟨f, hf⟩)
  have hP : IsProjectiveLimit μ (fun A : Finset (Site 0 0) => ν.map A.restrict) := h
  have hQ : IsProjectiveLimit ν (fun A : Finset (Site 0 0) => ν.map A.restrict) := fun _ => rfl
  have (A : Finset (Site 0 0)) : IsFiniteMeasure (ν.map A.restrict) := by
    have : IsProbabilityMeasure (ν.map A.restrict) :=
      (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict A).aemeasurable).2
        inferInstance
    infer_instance
  exact hP.unique hQ

end SigmaModel

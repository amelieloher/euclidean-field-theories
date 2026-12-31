module

public import Phi44.Defs.P1.Gibbs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Local-to-weak convergence on the product field space (paper lines 113 and 2705). -/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44.Proofs

/-- The probability marginal on a finite set of sites. -/
private def fieldMarginal (s : Finset Site) (μ : ProbabilityMeasure Field) :
    ProbabilityMeasure (s → ℝ) :=
  μ.map s.restrict

private theorem exists_open_cylinder_subset {G : Set Field} (hG : IsOpen G)
    {σ : Field} (hσ : σ ∈ G) :
    ∃ S : Finset Site, ∃ U : Set (S → ℝ),
      IsOpen U ∧ σ ∈ cylinder S U ∧ cylinder S U ⊆ G := by
  obtain ⟨S, u, hu, hsub⟩ := isOpen_pi_iff.mp hG σ hσ
  let U : Set (S → ℝ) := Set.univ.pi (fun x : S => u x)
  have heq : cylinder S U = (S : Set Site).pi u := by
    ext τ
    simp only [mem_cylinder, U, Set.mem_pi, Set.mem_univ, true_implies, Finset.restrict_def]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.property⟩
  refine ⟨S, U, isOpen_set_pi Set.finite_univ (fun x _ => (hu x x.property).1), ?_, ?_⟩
  · rw [heq]
    exact fun x hx => (hu x hx).2
  · exact heq ▸ hsub

private def openCylinders : Set (Set Field) :=
  {C | ∃ S : Finset Site, ∃ U : Set (S → ℝ),
    IsOpen U ∧ C = cylinder S U}

private theorem biUnion_mem_openCylinders (T : Finset (Set Field))
    (hT : ∀ t ∈ T, t ∈ openCylinders) : (⋃ t ∈ T, t) ∈ openCylinders := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨∅, ∅, isOpen_empty, (cylinder_empty _).symm⟩
  | @insert t T ht ih =>
    obtain ⟨S, U, hU, rfl⟩ := hT t (Finset.mem_insert_self _ _)
    obtain ⟨R, V, hV, heq⟩ := ih (fun r hr => hT r (Finset.mem_insert_of_mem hr))
    rw [Finset.set_biUnion_insert, heq, union_cylinder]
    exact ⟨S ∪ R, _, (hU.preimage (Finset.continuous_restrict₂ _)).union
      (hV.preimage (Finset.continuous_restrict₂ _)), rfl⟩

/-- Weak convergence of each finite-coordinate marginal implies weak convergence on fields. -/
private theorem tendsto_of_finiteMarginals {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure Field} {μ : ProbabilityMeasure Field}
    (h : ∀ S : Finset Site, Tendsto (fun i => fieldMarginal S (μs i)) l
      (𝓝 (fieldMarginal S μ))) :
    Tendsto μs l (𝓝 μ) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · simp
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  refine (le_liminf_iff (by isBoundedDefault)
    (by isBoundedDefault)).2 (fun r hr => ?_)
  have hr_top : r ≠ ∞ := (hr.trans_le le_top).ne
  have hr' : r.toNNReal < μ G := by
    rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hr_top,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  obtain ⟨T, hT, hrT, hTG⟩ := μ.exists_lt_measure_biUnion_of_isOpen
    (S := openCylinders) (fun O hO σ hσ => by
      obtain ⟨S, U, hU, hmem, hsub⟩ := exists_open_cylinder_subset hO hσ
      exact ⟨cylinder S U, ⟨S, U, hU, rfl⟩,
        (hU.preimage S.continuous_restrict).mem_nhds hmem, hsub⟩) hG hr'
  obtain ⟨S, U, hU, heq⟩ := biUnion_mem_openCylinders T hT
  have hmap (ν : ProbabilityMeasure Field) :
      (fieldMarginal S ν : Measure (S → ℝ)) U =
        (ν : Measure Field) (cylinder S U) :=
    ProbabilityMeasure.map_apply' ν S.continuous_restrict.measurable.aemeasurable hU.measurableSet
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h S) hU
  simp only [hmap] at hlim
  rw [heq] at hrT hTG
  have hr'' : r < (μ : Measure Field) (cylinder S U) := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.coe_toNNReal hr_top,
      ENNReal.coe_lt_coe]
    exact hrT
  refine ((le_liminf_iff (by isBoundedDefault)
    (by isBoundedDefault)).1 hlim r hr'').mono ?_
  exact fun i hi => hi.trans_le (measure_mono hTG)

/-- Local convergence with all moments implies weak convergence of probability laws. -/
theorem tendsto_probability_of_localMoments {μs : ℕ → ProbabilityMeasure Field}
    {μ : ProbabilityMeasure Field}
    (h : ConvergesLocallyWithMoments (fun n => (μs n : Measure Field)) μ) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_finiteMarginals
  intro s
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf : PolyBounded (f : (s → ℝ) → ℝ) := by
    refine ⟨‖f‖, 0, fun z => ?_⟩
    simpa only [pow_zero, mul_one, Real.norm_eq_abs] using f.norm_coe_le_norm z
  have hm (ν : ProbabilityMeasure Field) :
      ∫ z, f z ∂(fieldMarginal s ν : Measure (s → ℝ)) =
        ∫ φ, f (restrictTo s φ) ∂(ν : Measure Field) := by
    rw [fieldMarginal, ProbabilityMeasure.toMeasure_map]
    change (∫ z, f z ∂(ν : Measure Field).map (fun φ => restrictTo s φ)) = _
    have hr : Measurable (restrictTo s) := s.continuous_restrict.measurable
    exact integral_map (μ := (ν : Measure Field)) hr.aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  simp only [hm]
  exact (h s f f.continuous hf).2.2

end Phi44.Proofs

module

public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Statements.S9.GibbsMoments
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# The free state and the largest tempered Gibbs measure

The growing-box clause of Lemma 9.1 gives a tempered Gibbs limit. The local
convergence in the free-state law identifies this limit on every cylinder.
The largest state is the first existence and uniqueness claim of Lemma 9.2.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

private theorem eq_of_tempered_local_tests {μ ν : Measure Field}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (s : Finset Site) (F : BoundedContinuousFunction (s → ℝ) ℝ),
      (∫ φ, F (restrictTo s φ) ∂μ) = ∫ φ, F (restrictTo s φ) ∂ν) :
    μ = ν := by
  refine ext_of_generate_finite (measurableCylinders fun _ : Site => ℝ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro A hA
    obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders A).1 hA
    have hr : Measurable (restrictTo s) := s.continuous_restrict.measurable
    let μs : FiniteMeasure (s → ℝ) := ⟨μ.map (restrictTo s), Measure.isFiniteMeasure_map μ _⟩
    let νs : FiniteMeasure (s → ℝ) := ⟨ν.map (restrictTo s), Measure.isFiniteMeasure_map ν _⟩
    have he : μs = νs := by
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro F
      change (∫ z, F z ∂μ.map (restrictTo s)) = ∫ z, F z ∂ν.map (restrictTo s)
      rw [integral_map hr.aemeasurable F.continuous.measurable.aestronglyMeasurable,
        integral_map hr.aemeasurable F.continuous.measurable.aestronglyMeasurable]
      exact h s F
    have hmap := congrArg (fun m : FiniteMeasure (s → ℝ) => (m : Measure (s → ℝ)) B) he
    change μ.map (restrictTo s) B = ν.map (restrictTo s) B at hmap
    rwa [Measure.map_apply hr hB, Measure.map_apply hr hB] at hmap
  · rw [measure_univ, measure_univ]

/-- The box limit of the growing-volume moments lemma is the free state
(paper lines 2725 and 2748). -/
public theorem freeStateIsTemperedGibbs_of (h1 : FreeStateLaw.Stmt)
    (_h2 : SpecificationIsProbability.Stmt) (h3 : GibbsMoments.Stmt)
    (_h4 : DataGibbsIsProbability.Stmt) : FreeStateIsTemperedGibbs.Stmt := by
  intro g hg lam
  obtain ⟨_, _, _, hlim, _⟩ := h3 g hg {(lam, 0)} isCompact_singleton
  have hexhaust (x : Site) : ∀ᶠ n in atTop, x ∈ box n := by
    refine (eventually_all.2 fun k : Fin 4 => eventually_ge_atTop (x k).natAbs).mono ?_
    intro n hn
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
    have hk := hn k
    omega
  have hzero (n : ℕ) : ExteriorBoundedBy (box n) 0 0 := by
    intro x _
    simp only [Pi.zero_apply, abs_zero, le_rfl]
  obtain ⟨ns, γ, hns, hγ, hloc⟩ := hlim lam 0 (fun _ => lam) (fun _ => 0)
    (fun _ => 0) box (fun _ => 0) hexhaust hzero
    (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    tendsto_const_nhds tendsto_const_nhds
  obtain ⟨hprob, hfull⟩ := (h1 g hg lam).2.2
  let : IsProbabilityMeasure γ := hγ.1.1
  let : IsProbabilityMeasure (freeState g lam) := hprob
  have he : freeState g lam = γ := by
    apply eq_of_tempered_local_tests
    intro s F
    have hF : PolyBounded (F : (s → ℝ) → ℝ) := by
      refine ⟨‖F‖, 0, fun z => ?_⟩
      simpa only [pow_zero, mul_one, Real.norm_eq_abs] using F.norm_coe_le_norm z
    exact tendsto_nhds_unique
      ((hfull s F F.continuous hF).2.2.comp hns.tendsto_atTop)
      (hloc s F F.continuous hF).2.2
  rw [he]
  exact hγ

/-- Lemma 9.2 gives exactly one largest tempered Gibbs measure at zero field
(paper lines 2756 and 2781). -/
public theorem plusStateExistsUnique_of (h : ExtremalMeasures.Stmt) : PlusStateExistsUnique.Stmt := by
  intro g hg lam
  exact (h g hg lam).2.1

end Phi44.Proofs

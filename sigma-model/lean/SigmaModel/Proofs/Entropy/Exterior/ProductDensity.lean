module

public import SigmaModel.Statements.Entropy.Exterior
public import Mathlib.Probability.Independence.Integration

/-! Product densities for EntropyExteriorProductRatio, P2:L5319–5324. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.EntropyExterior

theorem pi_withDensity {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (base : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (base i)] (d : ∀ i, X i → ℝ≥0∞)
    (hd : ∀ i, Measurable (d i)) [∀ i, IsFiniteMeasure ((base i).withDensity (d i))] :
    Measure.pi (fun i => (base i).withDensity (d i)) =
      (Measure.pi base).withDensity (fun z => ∏ i, d i (z i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let g (i : I) := (s i).indicator (d i)
  have hg (i : I) : Measurable (g i) := (hd i).indicator (hs i)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have he (z : ∀ i, X i) :
      (Set.univ.pi s).indicator (fun z => ∏ i, d i (z i)) z = ∏ i, g i (z i) := by
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      apply Finset.prod_congr rfl
      intro i _
      exact (Set.indicator_of_mem (Set.mem_univ_pi.mp hz i) _).symm
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨i, hi⟩ : ∃ i, z i ∉ s i := by
        simpa [Set.mem_univ_pi] using hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [he]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (iIndepFun_pi (fun i => (hg i).aemeasurable)) (fun i => (hg i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∫⁻ x, g i x ∂base i := by
      rw [← (measurePreserving_eval base i).map_eq, lintegral_map (hg i) (measurable_pi_apply i)]
    _ = _ := by rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

theorem normalize_pi {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsFiniteMeasure (μ i)] (h0 : ∀ i, μ i Set.univ ≠ 0) :
    Measure.pi (fun i => normalize (μ i)) = normalize (Measure.pi μ) := by
  classical
  let : ∀ i, IsProbabilityMeasure (normalize (μ i)) := fun i => ⟨by
    rw [normalize, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (h0 i) (measure_ne_top _ _)]⟩
  apply Measure.pi_eq
  intro s hs
  simp only [normalize, Measure.smul_apply, smul_eq_mul, Measure.pi_univ, Measure.pi_pi]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  intro i hi j hj hij
  exact Or.inl (h0 i)

end SigmaModel.EntropyExterior

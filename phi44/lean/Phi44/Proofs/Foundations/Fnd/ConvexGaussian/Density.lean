module

public import Phi44.Statements.Foundations.Fnd.Gaussian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Lebesgue density for independent standard Gaussian coordinates

The product density is used for the noise at paper lines 282 and 592.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι]

private theorem gauss_real_product_density :
    (Measure.pi fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro S hS
  have hm := MeasurableSet.univ_pi hS
  rw [withDensity_apply _ hm, ← lintegral_indicator hm]
  let f (i : ι) : ℝ → ℝ := (S i).indicator (gaussianPDFReal 0 1)
  have hfn (i : ι) (x : ℝ) : 0 ≤ f i x :=
    indicator_nonneg (fun z _ => gaussianPDFReal_nonneg 0 1 z) x
  have hfi (i : ι) : Integrable (f i) :=
    (integrable_gaussianPDFReal 0 1).indicator (hS i)
  have he (x : ι → ℝ) :
      (univ.pi S).indicator (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i))) x =
        ENNReal.ofReal (∏ i, f i (x i)) := by
    classical
    by_cases h : x ∈ univ.pi S
    · rw [indicator_of_mem h]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) _).symm
    · rw [indicator_of_notMem h]
      have h' : ∃ i, x i ∉ S i := by
        simpa only [mem_univ_pi, not_forall] using h
      obtain ⟨i, hi⟩ := h'
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  simp_rw [he]
  have hI : Integrable (fun x : ι → ℝ => ∏ i, f i (x i)) :=
    Integrable.fintype_prod hfi
  have hN : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), 0 ≤ ∏ i, f i (x i) :=
    ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hfn i (x i)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hN, integral_fintype_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hfn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hS i),
    ← lintegral_indicator (hS i), ofReal_integral_eq_lintegral_ofReal (hfi i)
      (ae_of_all _ (hfn i))]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S i
  · rw [indicator_of_mem hx]
    exact congrArg ENNReal.ofReal (indicator_of_mem hx _)
  · rw [indicator_of_notMem hx]
    exact (congrArg ENNReal.ofReal (indicator_of_notMem hx _)).trans ENNReal.ofReal_zero

/-- The density of the standard Gaussian field with respect to product Lebesgue measure. -/
public theorem stdGaussianField_withDensity :
    stdGaussianField ι = (volume : Measure (ι → ℝ)).withDensity
      (fun x => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (-(1 / 2) * ∑ i, x i ^ 2))) := by
  rw [stdGaussianField, gauss_real_product_density]
  congr 1
  funext x
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  congr 1
  ring_nf

/-- A positive scalar times an exponential density is normalized by its total mass. -/
public theorem gibbsLaw_of_probability_density (W : (ι → ℝ) → ℝ) (hW : Measurable W)
    (k : ℝ) (hk : 0 < k) (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (k * Real.exp (-W x)))) :
    HasGibbsDensity W ∧ gibbsLaw W = μ := by
  let f : (ι → ℝ) → ℝ := fun x => k * Real.exp (-W x)
  have hmf : Measurable f := by dsimp [f]; fun_prop
  have hn : ∀ x, 0 ≤ f x := fun x => by dsimp [f]; positivity
  have hm : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    change (volume.withDensity (fun x => ENNReal.ofReal (k * Real.exp (-W x)))) Set.univ = 1
    rw [← hμ]
    exact measure_univ
  have hf := (lintegral_ofReal_ne_top_iff_integrable hmf.aestronglyMeasurable (ae_of_all _ hn)).mp
    (by rw [hm]; exact ENNReal.one_ne_top)
  have hInt : Integrable (fun x => Real.exp (-W x)) := by
    have := hf.const_mul k⁻¹
    simpa only [f, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] using this
  refine ⟨(hasGibbsDensity_iff_integrable W).mpr hInt, ?_⟩
  have hnorm : k * (∫ x, Real.exp (-W x)) = 1 := by
    rw [← integral_const_mul]
    change (∫ x, f x) = 1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable, hm,
      ENNReal.toReal_one]
  rw [gibbsLaw, Measure.tilted, hμ]
  congr 1
  funext x
  congr 1
  calc
    Real.exp (-W x) / (∫ z, Real.exp (-W z)) =
        (Real.exp (-W x) * 1) / (∫ z, Real.exp (-W z)) := by rw [mul_one]
    _ = k * Real.exp (-W x) := by
      rw [← hnorm, ← mul_assoc, mul_div_cancel_right₀ _ (integral_exp_pos hInt).ne', mul_comm]

/-- A change of coordinates pushes a density forward by composing it with the inverse. -/
public theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, e.measurableEmbedding.restrict_map,
    e.measurableEmbedding.lintegral_map]
  apply lintegral_congr
  intro x
  simp

end Phi44.Proofs

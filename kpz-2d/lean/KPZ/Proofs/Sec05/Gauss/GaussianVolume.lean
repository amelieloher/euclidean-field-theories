module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
The Lebesgue density and its square root for a standard Gaussian on a
finite-dimensional Euclidean space.
-/

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal

namespace KPZ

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

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The positive square root of the standard Gaussian density. -/
@[expose] public noncomputable def gaussWave (x : E) : ℝ :=
  Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ E) *
    Real.exp (-‖x‖ ^ 2 / 4)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussWave_sq (x : E) :
    gaussWave E x ^ 2 =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ E * Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [gaussWave, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The Gaussian measure is the square of the oscillator ground state times Lebesgue measure. -/
public theorem gauss_volume_density :
    stdGaussian E = (volume : Measure E).withDensity (fun x => ENNReal.ofReal (gaussWave E x ^ 2)) := by
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin d → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.measurableEquiv.symm
  have he : MeasurePreserving e (volume : Measure (Fin d → ℝ)) (volume : Measure E) :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d))
  have hs : stdGaussian E = (Measure.pi fun _ : Fin d => gaussianReal 0 1).map e := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    congr 1
    funext x
    have H := b.sum_repr (b.repr.symm (toLp 2 x))
    rw [LinearIsometryEquiv.apply_symm_apply] at H
    exact H
  rw [hs, gauss_real_product_density]
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (e.measurable hS), ← lintegral_indicator hS]
  have hm : Measurable (fun x : E => ENNReal.ofReal (gaussWave E x ^ 2)) := by
    unfold gaussWave
    fun_prop
  rw [← he.map_eq, lintegral_map (hm.indicator hS) e.measurable]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ S
  · rw [indicator_of_mem (show x ∈ e ⁻¹' S from hx), indicator_of_mem hx, gaussWave_sq]
    congr 1
    have hn : ‖e x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
      change ‖b.repr.symm (toLp 2 x)‖ ^ 2 = _
      rw [b.repr.symm.norm_map, EuclideanSpace.real_norm_sq_eq]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hn]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  · rw [indicator_of_notMem (show x ∉ e ⁻¹' S from hx), indicator_of_notMem hx]

end KPZ

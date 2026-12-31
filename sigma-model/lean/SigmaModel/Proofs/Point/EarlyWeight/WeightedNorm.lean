module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Field.Dual.Conditional

/-! Finite label-weighted squared norms and their comparison, for L7755–L7763. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointEarlyWeightTools

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} {μ : Measure (Config ι n)}

/-- A finite label weight preserves square integrability. -/
theorem weighted_memLp (w : ι → ℝ) (d : FormL2 μ) :
    MemLp (fun z : Config ι n × ι => w z.2 • d z) 2 (μ.prod Measure.count) := by
  classical
  have hw : Measurable w := measurable_of_countable w
  apply (Lp.memLp d).of_le_mul
    ((hw.comp measurable_snd).aestronglyMeasurable.smul (Lp.aestronglyMeasurable d))
    (c := ∑ x, |w x|)
  filter_upwards with z
  change ‖w z.2 • d z‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun x _ => abs_nonneg (w x)) (Finset.mem_univ z.2)) (norm_nonneg _)

/-- The weighted squared norm is the ordinary energy integral with the label weight squared. -/
theorem weighted_sq_integral (w : ι → ℝ) (d : FormL2 μ) :
    rangeWeightedNorm w d ^ 2 =
      ENNReal.ofReal (∫ z, w z.2 ^ 2 * ‖d z‖ ^ 2 ∂μ.prod Measure.count) := by
  let f := fun z : Config ι n × ι => w z.2 • d z
  have hf := weighted_memLp w d
  have he : rangeWeightedNorm w d = ENNReal.ofReal ‖hf.toLp f‖ := by
    rw [rangeWeightedNorm, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  rw [he, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
    PointDual.lp_norm_sq_eq_integral _ hf.coeFn_toLp]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp [norm_smul, Real.norm_eq_abs, mul_pow]

/-- A pointwise squared-weight inequality lifts to squared weighted energies. -/
theorem weighted_sq_le (w v : ι → ℝ) (d : FormL2 μ) (A D : ℝ)
    (h : ∀ z, w z ^ 2 ≤ A * v z ^ 2 + D) :
    (rangeWeightedNorm w d ^ 2).toReal ≤
      A * (rangeWeightedNorm v d ^ 2).toReal + D * ‖d‖ ^ 2 := by
  have hi (u : ι → ℝ) : Integrable
      (fun z : Config ι n × ι => u z.2 ^ 2 * ‖d z‖ ^ 2) (μ.prod Measure.count) := by
    have hm := weighted_memLp u d
    have hh := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hh
  have hd := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable d)).mp (Lp.memLp d)
  have hpos (u : ι → ℝ) : 0 ≤ ∫ z, u z.2 ^ 2 * ‖d z‖ ^ 2 ∂μ.prod Measure.count :=
    integral_nonneg fun _ => by positivity
  rw [weighted_sq_integral, weighted_sq_integral, ENNReal.toReal_ofReal (hpos _),
    ENNReal.toReal_ofReal (hpos _), PointDual.lp_norm_sq_eq_integral d Filter.EventuallyEq.rfl,
    ← integral_const_mul, ← integral_const_mul, ← integral_add ((hi v).const_mul A)
      (hd.const_mul D)]
  apply integral_mono_ae (hi w) (((hi v).const_mul A).add (hd.const_mul D))
  filter_upwards with z
  have hh := mul_le_mul_of_nonneg_right (h z.2) (sq_nonneg ‖d z‖)
  change w z.2 ^ 2 * ‖d z‖ ^ 2 ≤ A * (v z.2 ^ 2 * ‖d z‖ ^ 2) + D * ‖d z‖ ^ 2
  nlinarith only [hh]

/-- A finite weighted norm is finite. -/
theorem weighted_ne_top (w : ι → ℝ) (d : FormL2 μ) :
    rangeWeightedNorm w d ≠ ∞ := (weighted_memLp w d).eLpNorm_ne_top

omit [Fintype ι] [MeasurableSingletonClass ι] in
/-- The squared weighted norm agrees with the original norm on fields supported where
the weight equals one. -/
theorem weighted_of_supported (w : ι → ℝ) (d : FormL2 μ) (x : ι)
    (hw : w x = 1) (hd : ∀ᵐ z ∂μ.prod Measure.count, z.2 ≠ x → d z = 0) :
    rangeWeightedNorm w d = ENNReal.ofReal ‖d‖ := by
  rw [rangeWeightedNorm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  apply eLpNorm_congr_ae
  filter_upwards [hd] with z hz
  by_cases h : z.2 = x
  · simp [h, hw]
  · simp [hz h]

/-- A bound for finite weighted norms implies the corresponding real squared energy estimate. -/
theorem weighted_sq_propagation (w : ι → ℝ) (d e : FormL2 μ) {M : ℝ}
    (hM : 0 ≤ M) (h : rangeWeightedNorm w d ≤ ENNReal.ofReal M * rangeWeightedNorm w e) :
    (rangeWeightedNorm w d ^ 2).toReal ≤ M ^ 2 * (rangeWeightedNorm w e ^ 2).toReal := by
  have ht : ENNReal.ofReal M * rangeWeightedNorm w e ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weighted_ne_top w e)
  have hh := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hh
  have hh' := pow_le_pow_left₀ ENNReal.toReal_nonneg hh 2
  simpa only [ENNReal.toReal_pow, mul_pow] using hh'

/-- Converting the square energies back to the extended nonnegative real sum. -/
theorem weighted_sum_eq {I : Type*} [Fintype I] (w : ι → ℝ) (d : I → FormL2 μ) :
    (∑ i, rangeWeightedNorm w (d i) ^ 2) =
      ENNReal.ofReal (∑ i, (rangeWeightedNorm w (d i) ^ 2).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_toReal (ENNReal.pow_ne_top (weighted_ne_top w (d i)))]

end SigmaModel.PointEarlyWeightTools

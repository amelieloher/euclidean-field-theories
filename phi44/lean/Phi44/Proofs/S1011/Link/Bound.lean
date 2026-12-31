module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quarter-period force estimate

With position velocity distributed as the centred Gaussian of covariance `S`,
the Gaussian part of the preconditioned position equation has frequency one.
At a quarter period the initial position drops out. Its integrated force has
weight `cos t` of total mass one, so Cauchy–Schwarz in this probability measure
bounds the mean square without taking a supremum of time-dependent directions.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace Phi44.Proofs.Link

/-- At time `π/2` the solution of a forced unit oscillator is the initial velocity
minus the cosine-weighted integral of the force. -/
theorem quarterPeriod {x p force : ℝ → ℝ}
    (hx : ∀ t ∈ Icc 0 (Real.pi / 2), HasDerivAt x (p t) t)
    (hp : ∀ t ∈ Icc 0 (Real.pi / 2), HasDerivAt p (-x t - force t) t)
    (hf : ContinuousOn force (Icc 0 (Real.pi / 2))) :
    x (Real.pi / 2) - p 0 = -(∫ t in (0 : ℝ)..Real.pi / 2, Real.cos t * force t) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) :
      HasDerivAt (fun s => Real.sin s * x s + Real.cos s * p s)
        (-(Real.cos t * force t)) t := by
    convert ((Real.hasDerivAt_sin t).mul (hx t ht)).add
      ((Real.hasDerivAt_cos t).mul (hp t ht)) using 1
    ring
  have hh : IntervalIntegrable (fun t => -(Real.cos t * force t)) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le]
    exact (Real.continuous_cos.continuousOn.mul hf).neg
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
    (fun t ht => hd t (uIcc_of_le Real.pi_div_two_pos.le ▸ ht)) hh
  rw [intervalIntegral.integral_neg] at hi
  simpa only [Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero,
    Real.sin_zero, Real.cos_zero, zero_add] using hi.symm

/-- The probability measure of the force average over a quarter period. -/
private noncomputable def quarterWeight : Measure ℝ :=
  (volume.restrict (Ioc 0 (Real.pi / 2))).withDensity (fun t => ENNReal.ofReal (Real.cos t))

private theorem cos_nonneg_on_quarter {t : ℝ} (ht : t ∈ Ioc 0 (Real.pi / 2)) :
    0 ≤ Real.cos t :=
  Real.cos_nonneg_of_mem_Icc ⟨le_trans (neg_nonpos.mpr Real.pi_div_two_pos.le) ht.1.le, ht.2⟩

private instance : IsProbabilityMeasure quarterWeight := by
  constructor
  rw [quarterWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Real.continuous_cos.integrableOn_Ioc) ?_,
    ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_cos]
  · simp
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun _ => cos_nonneg_on_quarter)

/-- The Bochner integral against the force weight is the cosine-weighted interval integral. -/
private theorem integral_quarterWeight (f : ℝ → ℝ) :
    (∫ t, f t ∂quarterWeight) =
      ∫ t in (0 : ℝ)..Real.pi / 2, Real.cos t * f t := by
  change (∫ t, f t ∂(volume.restrict (Ioc 0 (Real.pi / 2))).withDensity
    (fun t => (↑(Real.cos t).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun t ht => ?_))
  change (Real.cos t).toNNReal • f t = Real.cos t * f t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (cos_nonneg_on_quarter ht), smul_eq_mul]

/-- The scalar Jensen bound for the weight in `quarterPeriod`, in lower-integral form. -/
private theorem sq_integral_quarterWeight_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (Real.pi / 2))) :
    ENNReal.ofReal ((∫ t, f t ∂quarterWeight) ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂quarterWeight := by
  have hInt : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 (Real.pi / 2)) → Integrable g quarterWeight := by
    intro g hg
    rw [quarterWeight, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (((Real.continuous_cos.continuousOn.mul hg).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    change Real.cos t * g t = (ENNReal.ofReal (Real.cos t)).toReal • g t
    rw [ENNReal.toReal_ofReal (cos_nonneg_on_quarter ht), smul_eq_mul]
  let m := ∫ t, f t ∂quarterWeight
  have h := integral_nonneg (μ := quarterWeight) (fun t => sq_nonneg (f t - m))
  have he (t : ℝ) : (f t - m) ^ 2 = f t ^ 2 - (2 * m) * f t + m ^ 2 := by ring
  simp_rw [he] at h
  rw [integral_add (f := fun t => f t ^ 2 - (2 * m) * f t) (g := fun _ => m ^ 2)
      ((hInt _ (hf.pow 2)).sub ((hInt _ hf).const_mul _))
      (integrable_const _),
    integral_sub (f := fun t => f t ^ 2) (g := fun t => (2 * m) * f t)
      (hInt _ (hf.pow 2)) ((hInt _ hf).const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  change 0 ≤ (∫ t, f t ^ 2 ∂quarterWeight) - (2 * m) * m + m ^ 2 at h
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun t => f t ^ 2) (hInt _ (hf.pow 2))
    (Eventually.of_forall fun t => sq_nonneg (f t))]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h])

/-- Average the quarter-period estimate over initial states. Tonelli evaluates the
time average using an upper bound on the second moment at every interior time. -/
theorem lintegral_quarterPeriod_le {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ] {force : ℝ × A → ℝ} (hf : Measurable force)
    (hc : ∀ a, ContinuousOn (fun t => force (t, a)) (Icc 0 (Real.pi / 2))) {B : ℝ≥0∞}
    (hB : ∀ t ∈ Ioc 0 (Real.pi / 2),
      (∫⁻ a, ENNReal.ofReal (force (t, a) ^ 2) ∂μ) ≤ B) :
    (∫⁻ a, ENNReal.ofReal ((∫ t in (0 : ℝ)..Real.pi / 2,
      Real.cos t * force (t, a)) ^ 2) ∂μ) ≤ B := by
  have hm : Measurable (fun p : ℝ × A => ENNReal.ofReal (force p ^ 2)) :=
    (hf.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ a, ∫⁻ t, ENNReal.ofReal (force (t, a) ^ 2) ∂quarterWeight ∂μ :=
      lintegral_mono fun a => by
        rw [← integral_quarterWeight]
        exact sq_integral_quarterWeight_le (hc a)
    _ = ∫⁻ t, ∫⁻ a, ENNReal.ofReal (force (t, a) ^ 2) ∂μ ∂quarterWeight :=
      (lintegral_lintegral_swap (μ := quarterWeight) (ν := μ)
        (f := fun t a => ENNReal.ofReal (force (t, a) ^ 2)) hm.aemeasurable).symm
    _ ≤ ∫⁻ _ : ℝ, B ∂quarterWeight := by
      apply lintegral_mono_ae
      apply (withDensity_absolutelyContinuous _ _).ae_le
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hB)
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

end Phi44.Proofs.Link

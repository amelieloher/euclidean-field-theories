module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Phi44Eps.Proofs.S10.Calculus.Signed

/-!
# Cosine transforms with a second moment

The estimates at small frequency used at paper line 4501 follow from the
quadratic cosine bound and its derivative.
-/

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

public theorem abs_cos_sub_one_le_sq (a : ℝ) : |Real.cos a - 1| ≤ a ^ 2 := by
  have h := Real.sin_sq_le_sq (x := a / 2)
  have he : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]; ring_nf
  rw [he, abs_of_nonpos (by nlinarith [sq_nonneg (Real.sin (a / 2))])]
  nlinarith

section Moment

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {a : X → ℝ} (ha : Measurable a) (hm : Integrable (fun x => a x ^ 2) μ)

include ha hm

/-- Differentiation of a cosine transform with a finite second moment. -/
public theorem cosine_hasDeriv (t : ℝ) :
    HasDerivAt (fun t => ∫ x, Real.cos (t * a x) ∂μ) (∫ x, -Real.sin (t * a x) * a x ∂μ) t := by
  have hbound : Integrable (fun x => 1 + a x ^ 2) μ := (integrable_const 1).add hm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (F := fun s x => Real.cos (s * a x)) (F' := fun s x => -Real.sin (s * a x) * a x) (bound := fun x => 1 + a x ^ 2) (μ := μ) (x₀ := t)
    univ_mem (.of_forall fun s => (Real.continuous_cos.measurable.comp (measurable_const.mul ha)).aestronglyMeasurable)
    (Integrable.of_bound (Real.continuous_cos.measurable.comp (measurable_const.mul ha)).aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _))
    ((Real.continuous_sin.measurable.comp (measurable_const.mul ha)).neg.mul ha).aestronglyMeasurable
    (.of_forall fun x s _ => ?_) hbound (.of_forall fun x s _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_neg]
    calc |Real.sin (s * a x)| * |a x| ≤ 1 * |a x| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; nlinarith [sq_nonneg (|a x| - 1), sq_abs (a x)]
  · simpa only [id_eq, one_mul] using ((hasDerivAt_id s).mul_const (a x)).cos

public theorem cosine_deriv_continuous : Continuous (fun t : ℝ => ∫ x, -Real.sin (t * a x) * a x ∂μ) := by
  refine continuous_of_dominated (bound := fun x => 1 + a x ^ 2) (fun t => ?_) (fun t => .of_forall fun x => ?_)
    ((integrable_const 1).add hm) (.of_forall fun x => by fun_prop)
  · exact ((Real.continuous_sin.measurable.comp (measurable_const.mul ha)).neg.mul ha).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_neg]
    calc |Real.sin (t * a x)| * |a x| ≤ 1 * |a x| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; nlinarith [sq_nonneg (|a x| - 1), sq_abs (a x)]

omit [IsFiniteMeasure μ] in
public theorem cosine_deriv_bound (t : ℝ) :
    |∫ x, -Real.sin (t * a x) * a x ∂μ| ≤ |t| * ∫ x, a x ^ 2 ∂μ := by
  have h : ∀ x, |-Real.sin (t * a x) * a x| ≤ |t| * a x ^ 2 := by
    intro x
    rw [abs_mul, abs_neg]
    calc |Real.sin (t * a x)| * |a x| ≤ |t * a x| * |a x| := mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)
      _ = _ := by rw [abs_mul, mul_assoc, abs_mul_abs_self, sq]
  have hi : Integrable (fun x => |-Real.sin (t * a x) * a x|) μ :=
    (hm.const_mul |t|).mono' (Continuous.measurable continuous_abs |>.comp ((Real.continuous_sin.measurable.comp (measurable_const.mul ha)).neg.mul ha) |>.aestronglyMeasurable)
      (.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_abs] using h x)
  exact (abs_integral_le_integral_abs).trans ((integral_mono hi (hm.const_mul _) h).trans_eq (integral_const_mul _ _))

public theorem cosine_mass_bound (t : ℝ) :
    |(∫ x, Real.cos (t * a x) ∂μ) - μ.real univ| ≤ t ^ 2 * ∫ x, a x ^ 2 ∂μ := by
  have hc : Integrable (fun x => Real.cos (t * a x)) μ :=
    Integrable.of_bound (Real.continuous_cos.measurable.comp (measurable_const.mul ha)).aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have he : (∫ x, (1 : ℝ) ∂μ) = μ.real univ := by simp
  rw [← he, ← integral_sub hc (integrable_const 1)]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hc.sub (integrable_const 1)).abs (hm.const_mul _) (fun x => ?_)).trans_eq (integral_const_mul _ _))
  rw [← mul_pow]
  exact abs_cos_sub_one_le_sq _

end Moment

public theorem abs_measure_cos_le (μ : Measure Space) [IsFiniteMeasure μ] (q : Space) :
    |measureFourier μ q| ≤ μ.real univ := by
  unfold measureFourier
  exact (abs_integral_le_integral_abs).trans ((integral_mono (Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => by simp [Real.abs_cos_le_one]))
    (integrable_const 1) (fun _ => Real.abs_cos_le_one _)).trans_eq (by simp))

public theorem defect_fourier_eq {ε : ℝ} {r : ℝ} [IsFiniteMeasure (freeCutCov ε r)] (q : Space) :
    signedFourier (covDefect ε r) q = signedFourier (shiftedCov ε r) q - measureFourier (freeCutCov ε r) q := by
  have hc (μ : SignedMeasure Space) : Integrable (fun x : Space => Real.cos ⟪q, x⟫) μ.variation := by
    have := KernelNorm.isFiniteMeasure_variation μ
    exact Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  rw [covDefect, signedFourier, VectorMeasure.integral_sub_vectorMeasure (hc _) (hc _)]
  have h : Integrable (fun x : Space => Real.cos ⟪q, x⟫) (freeCutCov ε r) :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  rw [KernelNorm.integral_signedDiff _ _ h (integrable_zero_measure (f := fun x : Space => Real.cos ⟪q, x⟫)), integral_zero_measure, sub_zero]
  rfl

end Phi44Eps.Proofs.Bounds

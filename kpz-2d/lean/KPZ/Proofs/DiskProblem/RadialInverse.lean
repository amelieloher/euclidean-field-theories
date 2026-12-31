module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial Dirichlet inverse

The substitution `τ = a * t` in the inner integral in the radial inverse
of `-Δ` removes the division by the radius at zero.
-/

open MeasureTheory Set

namespace KPZ.DiskProblem

public noncomputable section

/-- Continuous profiles on the closed interval of disk radii. -/
abbrev Profile := C(Icc (0 : ℝ) 1, ℝ)

private def extendProfile (g : Profile) (r : ℝ) : ℝ :=
  g (projIcc 0 1 zero_le_one r)

private lemma continuous_extendProfile (g : Profile) : Continuous (extendProfile g) :=
  g.continuous.comp continuous_projIcc

private def radialAverage (g : Profile) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * extendProfile g (a * t)

private lemma continuous_radialAverage (g : Profile) : Continuous (radialAverage g) := by
  have h : Continuous (Function.uncurry (fun a t : ℝ => t * extendProfile g (a * t))) := by
    have hg := continuous_extendProfile g
    fun_prop
  convert continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) h
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
  funext a
  unfold radialAverage
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (integral_Icc_eq_integral_Ioc (μ := (volume : Measure ℝ))).symm

/-- Integral of the radial flux from radius `r` up to the boundary. -/
def radialInverse (g : Profile) (r : ℝ) : ℝ :=
  ∫ a in r..1, a * radialAverage g a

private lemma hasDerivAt_radialInverse (g : Profile) (r : ℝ) :
    HasDerivAt (radialInverse g) (-(r * radialAverage g r)) r := by
  have h : Continuous (fun a : ℝ => a * radialAverage g a) :=
    continuous_id.mul (continuous_radialAverage g)
  exact intervalIntegral.integral_hasDerivAt_left
    (f := fun a : ℝ => a * radialAverage g a) (a := r) (b := 1)
    (h.intervalIntegrable r 1) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The derivative formula for the radial inverse, valid also at the origin. -/
theorem hasDerivAt_radialInverse_integral (g : Profile) (r : ℝ) :
    HasDerivAt (radialInverse g)
      (-(r * ∫ t in (0 : ℝ)..1, t * g (projIcc 0 1 zero_le_one (r * t)))) r :=
  hasDerivAt_radialInverse g r

/-- The derivative of the radial inverse has a continuous extension through zero. -/
theorem radialInverse_contDiff (g : Profile) : ContDiff ℝ 1 (radialInverse g) := by
  apply (contDiff_one_iff_deriv).2
  refine ⟨fun r => (hasDerivAt_radialInverse g r).differentiableAt, ?_⟩
  have h : deriv (radialInverse g) = fun r => -(r * radialAverage g r) :=
    funext fun r => (hasDerivAt_radialInverse g r).deriv
  rw [h]
  exact (continuous_id.mul (continuous_radialAverage g)).neg

/-- The radial inverse vanishes on the Dirichlet boundary. -/
theorem radialInverse_one (g : Profile) : radialInverse g 1 = 0 :=
  intervalIntegral.integral_same

private lemma norm_radialAverage_le (g : Profile) (a : ℝ) :
    ‖radialAverage g a‖ ≤ ‖g‖ := by
  unfold radialAverage
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖) ?_).trans_eq ?_
  · intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Real.norm_of_nonneg ht.1.le, ← one_mul ‖g‖]
    exact mul_le_mul ht.2 (g.norm_coe_le_norm _) (norm_nonneg _) zero_le_one
  · norm_num

/-- Uniform bound for the radial Dirichlet inverse on the closed disk. -/
theorem norm_radialInverse_le (g : Profile) {r : ℝ} (hr : r ∈ Icc 0 1) :
    ‖radialInverse g r‖ ≤ ‖g‖ := by
  unfold radialInverse
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖) ?_).trans ?_
  · intro a ha
    rw [Set.uIoc_of_le hr.2] at ha
    rw [norm_mul, Real.norm_of_nonneg (hr.1.trans ha.1.le), ← one_mul ‖g‖]
    exact mul_le_mul ha.2 (norm_radialAverage_le g a) (norm_nonneg _) zero_le_one
  · rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
    nlinarith [mul_nonneg hr.1 (norm_nonneg g)]

/-- Nonnegative data give a nonnegative radial Dirichlet solution. -/
theorem radialInverse_nonneg (g : Profile) (hg : ∀ t, 0 ≤ g t) {r : ℝ}
    (hr : r ∈ Icc 0 1) : 0 ≤ radialInverse g r := by
  apply intervalIntegral.integral_nonneg hr.2
  intro a ha
  apply mul_nonneg (hr.1.trans ha.1)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  exact mul_nonneg ht.1 (hg _)

private lemma radialAverage_add (g h : Profile) (a : ℝ) :
    radialAverage (g + h) a = radialAverage g a + radialAverage h a := by
  have hc (f : Profile) : Continuous (fun t : ℝ => t * extendProfile f (a * t)) :=
    continuous_id.mul ((continuous_extendProfile f).comp (continuous_const.mul continuous_id))
  simpa only [radialAverage, extendProfile, ContinuousMap.add_apply, mul_add] using
    (intervalIntegral.integral_add ((hc g).intervalIntegrable 0 1)
      ((hc h).intervalIntegrable 0 1))

private lemma radialAverage_smul (c : ℝ) (g : Profile) (a : ℝ) :
    radialAverage (c • g) a = c * radialAverage g a := by
  simp only [radialAverage, extendProfile, ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c, intervalIntegral.integral_const_mul]

private lemma radialInverse_add (g h : Profile) (r : ℝ) :
    radialInverse (g + h) r = radialInverse g r + radialInverse h r := by
  have hc (f : Profile) : Continuous (fun a : ℝ => a * radialAverage f a) :=
    continuous_id.mul (continuous_radialAverage f)
  simp only [radialInverse, radialAverage_add, mul_add]
  exact intervalIntegral.integral_add ((hc g).intervalIntegrable r 1)
    ((hc h).intervalIntegrable r 1)

private lemma radialInverse_smul (c : ℝ) (g : Profile) (r : ℝ) :
    radialInverse (c • g) r = c * radialInverse g r := by
  simp only [radialInverse, radialAverage_smul]
  simp_rw [mul_left_comm _ c, intervalIntegral.integral_const_mul]

private def radialInverseLinear : Profile →ₗ[ℝ] Profile where
  toFun g := ⟨fun r => radialInverse g r,
    (radialInverse_contDiff g).continuous.comp continuous_subtype_val⟩
  map_add' g h := ContinuousMap.ext fun r => radialInverse_add g h r
  map_smul' c g := ContinuousMap.ext fun r => radialInverse_smul c g r

/-- The radial Dirichlet inverse as a bounded operator on continuous profiles. -/
def radialInverseCLM : Profile →L[ℝ] Profile :=
  radialInverseLinear.mkContinuous 1 fun g => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
    exact fun r => norm_radialInverse_le g r.property

theorem radialInverseCLM_apply (g : Profile) (r : Icc (0 : ℝ) 1) :
    radialInverseCLM g r = radialInverse g r := by
  rfl

theorem norm_radialInverseCLM_le : ‖radialInverseCLM‖ ≤ 1 :=
  radialInverseCLM.opNorm_le_bound zero_le_one fun g => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
    exact fun r => (radialInverseCLM_apply g r).symm ▸ norm_radialInverse_le g r.property

end

end KPZ.DiskProblem

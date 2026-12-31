module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Tangent.Kernel
import KPZ.Proofs.Sec05.HelfferSjostrand.Tangent.Estimate

/-!
# Fréchet differentiation of the kernel flow

The derivative in the initial height used in (2.4) is the linear operator of
normalized kernel averages.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.Foundations.FlowTangent.KernelData

open PeriodicHeight

variable {l : ℝ≥0∞} {F : Height → Height} (D : KernelData l F)

private theorem shift_periodic {h h' : Height} (hp : IsPeriodic l h)
    {a : PeriodicHeight l} {c : ℝ} (he : ∀ x, h' x = h x + Real.log (a.1 x + c)) :
    IsPeriodic l h' := fun z hz x => by
  rw [he, he x, hp z hz x, a.isPeriodic z hz x]

private theorem mean_shift (h : Height) (hp : IsPeriodic l h) (a : PeriodicHeight l)
    (c : ℝ) (h' : Height) (hc : ∀ x, 0 < a.1 x + c)
    (he : ∀ x, h' x = h x + Real.log (a.1 x + c)) (y : Plane) :
    (∫ x, a.1 x ∂D.law h y) + c = Real.exp (F h' y - F h y) := by
  let : IsProbabilityMeasure (D.law h y) := D.law_probability h hp y
  rw [D.exp_output_sub h h' (shift_periodic hp he) y (a := fun x => a.1 x + c) (by
    intro x
    rw [he x, Real.exp_add, Real.exp_log (hc x)])]
  rw [integral_add (PeriodicHeight.integrable _ a) (integrable_const c)]
  simp

private theorem mean_regular (h : Height) (hp : IsPeriodic l h) (a : PeriodicHeight l) :
    Continuous (fun y => ∫ x, a.1 x ∂D.law h y) ∧
    IsPeriodic l (fun y => ∫ x, a.1 x ∂D.law h y) := by
  let c := ‖a‖ + 1
  have hc (x : Plane) : 0 < a.1 x + c := by
    have := (abs_le.mp (abs_apply_le_norm a x)).1
    dsimp [c]
    linarith only [this]
  let h' : Height := ⟨fun x => h x + Real.log (a.1 x + c),
    h.continuous.add ((a.1.continuous.add continuous_const).log fun x => (hc x).ne')⟩
  have he (x : Plane) : h' x = h x + Real.log (a.1 x + c) := rfl
  have e : (fun y => ∫ x, a.1 x ∂D.law h y) =
      fun y => Real.exp (F h' y - F h y) - c :=
    funext fun y => eq_sub_of_add_eq (D.mean_shift h hp a c h' hc he y)
  rw [e]
  refine ⟨(Real.continuous_exp.comp
    ((F h').continuous.sub (F h).continuous)).sub continuous_const, ?_⟩
  intro z hz y
  change Real.exp (F h' (y + z) - F h (y + z)) - c = Real.exp (F h' y - F h y) - c
  rw [D.periodic_output h' (shift_periodic hp he) z hz y, D.periodic_output h hp z hz y]

private def mean (h : Height) (a : PeriodicHeight l) : PeriodicHeight l :=
  toPeriodic l fun y => ∫ x, a.1 x ∂D.law h y

private theorem mean_apply (h : Height) (hp : IsPeriodic l h) (a : PeriodicHeight l)
    (y : Plane) : (D.mean h a).1 y = ∫ x, a.1 x ∂D.law h y := by
  obtain ⟨hc, hper⟩ := D.mean_regular h hp a
  exact toPeriodic_apply D.period_pos D.period_lt_top hc hper y

private theorem mean_bound (h : Height) (hp : IsPeriodic l h) (a : PeriodicHeight l) :
    ‖D.mean h a‖ ≤ ‖a‖ := by
  apply (norm_le_iff (norm_nonneg a)).2
  intro y
  rw [D.mean_apply h hp, ← Real.norm_eq_abs]
  let : IsProbabilityMeasure (D.law h y) := D.law_probability h hp y
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := D.law h y)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_apply_le_norm a x)))

private def tangent (h : Height) (hp : IsPeriodic l h) : PeriodicHeight l →L[ℝ] PeriodicHeight l :=
  LinearMap.mkContinuous
    { toFun := D.mean h
      map_add' := fun a b => by
        apply PeriodicHeight.ext
        intro y
        change (D.mean h (a + b)).1 y = (D.mean h a).1 y + (D.mean h b).1 y
        rw [D.mean_apply h hp, D.mean_apply h hp, D.mean_apply h hp]
        let : IsProbabilityMeasure (D.law h y) := D.law_probability h hp y
        exact integral_add (PeriodicHeight.integrable _ a) (PeriodicHeight.integrable _ b)
      map_smul' := fun c a => by
        apply PeriodicHeight.ext
        intro y
        change (D.mean h (c • a)).1 y = c * (D.mean h a).1 y
        rw [D.mean_apply h hp, D.mean_apply h hp]
        exact integral_smul c (fun x => a.1 x) }
    1 (fun a => by
      change ‖D.mean h a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact D.mean_bound h hp a)

private theorem tangent_apply (h : Height) (hp : IsPeriodic l h) (a : PeriodicHeight l)
    (y : Plane) : (D.tangent h hp a).1 y = ∫ x, a.1 x ∂D.law h y :=
  D.mean_apply h hp a y

private theorem tangent_deriv (h : Height) (hp : IsPeriodic l h) :
    HasFDerivAt (fun g : PeriodicHeight l => toPeriodic l (F g.1.toContinuousMap))
      (D.tangent h hp) (toPeriodic l h) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(continuous_norm.continuousAt (x := (0 : PeriodicHeight l))).eventually
    (gt_mem_nhds (show ‖(0 : PeriodicHeight l)‖ < 2 * ε by simpa using hε))] with u hu
  have he : (toPeriodic l h + u).1.toContinuousMap = h + u.1.toContinuousMap := by
    apply ContinuousMap.ext
    intro x
    change (toPeriodic l h).1 x + u.1 x = h x + u.1 x
    rw [toPeriodic_apply D.period_pos D.period_lt_top h.continuous hp]
  simp only [he, toContinuousMap_toPeriodic D.period_pos D.period_lt_top hp]
  apply (norm_le_iff (mul_nonneg hε.le (norm_nonneg u))).2
  intro y
  have hp' : IsPeriodic l (h + u.1.toContinuousMap : Height) := by
    rw [← he]
    exact (toPeriodic l h + u).isPeriodic
  change |(toPeriodic l (F (h + u.1.toContinuousMap))).1 y -
    (toPeriodic l (F h)).1 y - (D.tangent h hp u).1 y| ≤ ε * ‖u‖
  rw [toPeriodic_apply D.period_pos D.period_lt_top (F _).continuous (D.periodic_output _ hp'),
    toPeriodic_apply D.period_pos D.period_lt_top (F h).continuous (D.periodic_output h hp),
    D.tangent_apply h hp u]
  exact (D.remainder h hp u y).trans (by
    have hmul := mul_le_mul_of_nonneg_right (show ‖u‖ ≤ 2 * ε from hu.le) (norm_nonneg u)
    linarith only [hmul])

include D in
/-- Pathwise differentiability, stability of the derivative, and the logarithmic shift identity. -/
theorem derivative (h : Height) (hp : IsPeriodic l h) :
    let G := fun g : PeriodicHeight l => toPeriodic l (F g.1.toContinuousMap)
    let J := fun h : Height => fderiv ℝ G (toPeriodic l h)
    HasFDerivAt G (J h) (toPeriodic l h) ∧ ‖J h‖ ≤ 1 ∧
      (∀ h' : Height, IsPeriodic l h' → ‖J h' - J h‖ ≤ 2 * ‖toPeriodic l h' - toPeriodic l h‖) ∧
      ∀ (a : PeriodicHeight l) (c : ℝ) (h' : Height), (∀ x, 0 < a.1 x + c) →
        (∀ x, h' x = h x + Real.log (a.1 x + c)) →
        ∀ y, (J h a).1 y + c = Real.exp (F h' y - F h y) := by
  have e := (D.tangent_deriv h hp).fderiv
  simp only [e]
  refine ⟨D.tangent_deriv h hp, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      rw [one_mul]
      exact D.mean_bound h hp a
  · intro h' hp'
    have e' := (D.tangent_deriv h' hp').fderiv
    simp only [e']
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _))
    intro a
    apply (norm_le_iff (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))).2
    intro y
    change |(D.tangent h' hp' a).1 y - (D.tangent h hp a).1 y| ≤ _
    rw [D.tangent_apply h' hp', D.tangent_apply h hp]
    exact D.law_sub_le h h' hp hp' a y
  · intro a c h' hc he y
    rw [D.tangent_apply h hp]
    exact D.mean_shift h hp a c h' hc he y

end KPZ.Foundations.FlowTangent.KernelData

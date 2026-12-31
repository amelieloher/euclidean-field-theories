module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Periodic
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Flow.Mass.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Normalized kernel averages

The positive kernel of the height flow (2.2) defines a probability measure for each
initial height and each output point. Its averages give the tangent flow used in (2.4).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZ.Foundations.FlowTangent

variable {l : ℝ≥0∞}

/-- The pathwise kernel representation and comparison for the height flow. -/
structure KernelData (l : ℝ≥0∞) (F : Height → Height) where
  period_pos : 0 < l
  period_lt_top : l < ⊤
  kernel : Plane × Plane → ℝ
  continuous_kernel : Continuous kernel
  positive_kernel : ∀ z, 0 < kernel z
  periodic_output : ∀ h : Height, IsPeriodic l h → IsPeriodic l (F h)
  compare : ∀ (h h' : Height) (c : ℝ), IsPeriodic l h → IsPeriodic l h' →
    (∀ x, h' x ≤ h x + c) → ∀ y, F h' y ≤ F h y + c
  exp_output : ∀ h : Height, IsPeriodic l h → ∀ y,
    Real.exp (F h y) = ∫ x in cell l, kernel (x, y) * Real.exp (h x)

namespace KernelData

variable {F : Height → Height} (D : KernelData l F)

include D in
private theorem integrable_cell {f : Plane → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (cell l)) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)
    hf.continuousOn).mono_set (cell_subset_ball D.period_pos D.period_lt_top)

/-- The normalized real-valued density of the kernel at the output point. -/
@[expose] def density (h : Height) (y x : Plane) : ℝ :=
  D.kernel (x, y) * Real.exp (h x - F h y)

private theorem density_continuous (h : Height) (y : Plane) : Continuous (D.density h y) :=
  (D.continuous_kernel.comp (continuous_id.prodMk continuous_const)).mul
    (Real.continuous_exp.comp (h.continuous.sub continuous_const))

theorem density_pos (h : Height) (y x : Plane) : 0 < D.density h y x :=
  mul_pos (D.positive_kernel _) (Real.exp_pos _)

theorem density_integral (h : Height) (hp : IsPeriodic l h) (y : Plane) :
    ∫ x in cell l, D.density h y x = 1 := by
  simp_rw [density, Real.exp_sub, ← mul_div_assoc]
  rw [integral_div, ← D.exp_output h hp y, div_self (Real.exp_ne_zero _)]

private def densityNN (h : Height) (y : Plane) (x : Plane) : ℝ≥0 :=
  ⟨D.density h y x, (D.density_pos h y x).le⟩

private theorem densityNN_measurable (h : Height) (y : Plane) :
    Measurable (D.densityNN h y) :=
  (D.density_continuous h y).subtype_mk (fun x => (D.density_pos h y x).le) |>.measurable

/-- The probability law averaging tangent directions at an output point. -/
def law (h : Height) (y : Plane) : Measure Plane :=
  (volume.restrict (cell l)).withDensity fun x => (D.densityNN h y x : ℝ≥0∞)

theorem law_probability (h : Height) (hp : IsPeriodic l h) (y : Plane) :
    IsProbabilityMeasure (D.law h y) := by
  constructor
  unfold law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have e (x : Plane) : (D.densityNN h y x : ℝ≥0∞) = ENNReal.ofReal (D.density h y x) := by
    unfold ENNReal.ofReal
    congr 1
    apply Subtype.ext
    exact (Real.coe_toNNReal _ (D.density_pos h y x).le).symm
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (D.integrable_cell (D.density_continuous h y))
    (ae_of_all _ fun x => (D.density_pos h y x).le), D.density_integral h hp y, ENNReal.ofReal_one]

theorem law_integral (h : Height) (y : Plane) (a : Plane → ℝ) :
    ∫ x, a x ∂D.law h y = ∫ x in cell l, D.density h y x * a x := by
  unfold law
  rw [integral_withDensity_eq_integral_smul (D.densityNN_measurable h y)]
  rfl

theorem integrable_density_mul (h : Height) (y : Plane) {a : Plane → ℝ} (ha : Continuous a) :
    Integrable (fun x => D.density h y x * a x) (volume.restrict (cell l)) :=
  D.integrable_cell ((D.density_continuous h y).mul ha)

theorem exp_output_sub (h h' : Height) (hp' : IsPeriodic l h') (y : Plane)
    {a : Plane → ℝ} (ha : ∀ x, Real.exp (h' x) = Real.exp (h x) * a x) :
    Real.exp (F h' y - F h y) = ∫ x, a x ∂D.law h y := by
  rw [Real.exp_sub, D.exp_output h' hp' y, ← integral_div, D.law_integral]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change D.kernel (x, y) * Real.exp (h' x) / Real.exp (F h y) = D.density h y x * a x
    rw [ha x, density, Real.exp_sub]
    ring

/-- The remainder `|F(h + u)(y) - F(h)(y) - ∫ u d(law h y)|` is bounded by `‖u‖²/2` by the second
derivative bound for the cumulant generating function of `u`. -/
theorem remainder (h : Height) (hp : IsPeriodic l h) (u : PeriodicHeight l) (y : Plane) :
    |F (h + u.1.toContinuousMap) y - F h y - ∫ x, u.1 x ∂D.law h y| ≤ ‖u‖ ^ 2 / 2 := by
  let : IsProbabilityMeasure (D.law h y) := D.law_probability h hp y
  have hp' : IsPeriodic l (h + u.1.toContinuousMap : Height) := fun z hz x => by
    change h (x + z) + u.1 (x + z) = h x + u.1 x
    rw [hp z hz x, u.isPeriodic z hz x]
  have he := D.exp_output_sub h _ hp' y (a := fun x => Real.exp (u.1 x)) (by
    intro x
    change Real.exp (h x + u.1 x) = _
    rw [Real.exp_add])
  have hc : cgf (fun x => u.1 x) (D.law h y) 1 =
      F (h + u.1.toContinuousMap) y - F h y := by
    rw [cgf, mgf]
    simp only [one_mul]
    rw [← he, Real.log_exp]
  rw [← hc]
  exact FlowMassProof.abs_cgf_sub_mean_le u.1.continuous.measurable
    (PeriodicHeight.abs_apply_le_norm u)

end KernelData
end KPZ.Foundations.FlowTangent

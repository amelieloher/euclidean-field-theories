module

public import KPZ.Proofs.Sec09a.LocalTest.TestPaths
import KPZ.Proofs.Sec09a.LocalTest.MixedMoments
import KPZ.Proofs.Foundations.FeynmanKac.Drift
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Endpoint densities in the moment formula

The heat kernels and unit disk indicators of Step 2 of the proof of Lemma 9.10.
Equal drifts cancel from the free bridge cut density.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- Finite product laws with densities have the product density. -/
public theorem pi_withDensity {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (f : Fin n → E → ℝ≥0∞)
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] (hf : ∀ i, Measurable (f i)) :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  rw [lintegral_fin_prod _ f hf]
  simp_rw [withDensity_apply _ (hS _)]

/-- The density of the test endpoints with respect to the product of planar volumes. -/
@[expose] public noncomputable def testEndsDensity (x u : Plane) (z : Plane × Plane) : ℝ≥0∞ :=
  (Metric.closedBall x 1).indicator 1 z.1 *
    (Metric.closedBall (x + (1 / 4 : ℝ) • u) 1).indicator 1 z.2 *
    ENNReal.ofReal (heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u) / Real.pi)

public theorem measurable_testEndsDensity (x u : Plane) : Measurable (testEndsDensity x u) := by
  have hD (c : Plane) : Measurable ((Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  have hK : Measurable (fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u) / Real.pi)) := by
    unfold heatKernel
    fun_prop
  exact ((hD x).comp measurable_fst).mul ((hD _).comp measurable_snd) |>.mul hK

/-- The product restrictions in the free test law become its endpoint indicators. -/
public theorem testEnds_eq_withDensity (x u : Plane) :
    testEnds x u = volume.withDensity (testEndsDensity x u) := by
  rw [testEnds, Measure.prod_restrict, ← withDensity_indicator
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)]
  congr 1
  funext z
  by_cases hx : z.1 ∈ Metric.closedBall x (1 : ℝ) <;>
    by_cases hz : z.2 ∈ Metric.closedBall (x + (1 / 4 : ℝ) • u) (1 : ℝ) <;>
    simp only [testEndsDensity, indicator, mem_prod, hx, hz, Pi.one_apply, ite_true, ite_false,
      true_and, false_and, one_mul, zero_mul, mul_zero]

private theorem joinDensity_drift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y z α : Plane) :
    ENNReal.ofReal (heatKernel (a + b) (y - x - (a + b) • α)) *
      ENNReal.ofReal (heatKernel a (z - x) * heatKernel b (y - z) / heatKernel (a + b) (y - x)) =
    ENNReal.ofReal (heatKernel a (z - x - a • α)) *
      ENNReal.ofReal (heatKernel b (y - z - b • α)) := by
  have h := Foundations.FeynmanKac.drift_joinDensity
    (n := 1) (s := a) (t := a + b) ha (lt_add_of_pos_right _ hb)
    (fun _ => α) (fun _ => x) (fun _ => y) (fun _ => z)
  have he : a + b - a = b := by ring
  simpa only [Foundations.FeynmanKac.joinDensityPi, Foundations.FeynmanKac.joinDensity,
    Fin.prod_univ_one, he, sub_zero] using h

/-- The two-cut bridge density with drift in all three segments, multiplied by the
free density of the overall drifted displacement. -/
public theorem two_cut_density_drift {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x z z' y α : Plane) :
    ENNReal.ofReal (heatKernel (a + b + c) (y - x - (a + b + c) • α)) *
      ENNReal.ofReal (heatKernel a (z - x) * heatKernel b (z' - z) * heatKernel c (y - z') /
        heatKernel (a + b + c) (y - x)) =
      ENNReal.ofReal (heatKernel a (z - x - a • α)) *
        ENNReal.ofReal (heatKernel b (z' - z - b • α)) *
        ENNReal.ofReal (heatKernel c (y - z' - c • α)) := by
  have hp := KPZ.Foundations.HeightHeat.kernel_pos (add_pos hb hc) (y - z)
  have hq := KPZ.Foundations.HeightHeat.kernel_pos (add_pos ha (add_pos hb hc)) (y - x)
  have hr := KPZ.Foundations.HeightHeat.kernel_pos ha (z - x)
  have hs := KPZ.Foundations.HeightHeat.kernel_pos hb (z' - z)
  have ht := KPZ.Foundations.HeightHeat.kernel_pos hc (y - z')
  have he :
      ENNReal.ofReal (heatKernel a (z - x) * heatKernel b (z' - z) * heatKernel c (y - z') /
        heatKernel (a + (b + c)) (y - x)) =
      ENNReal.ofReal (heatKernel a (z - x) * heatKernel (b + c) (y - z) /
        heatKernel (a + (b + c)) (y - x)) *
      ENNReal.ofReal (heatKernel b (z' - z) * heatKernel c (y - z') / heatKernel (b + c) (y - z)) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hr.le hp.le) hq.le)]
    congr 1
    field_simp [hp.ne', hq.ne']
  rw [add_assoc a b c, he, ← mul_assoc, joinDensity_drift ha (add_pos hb hc), mul_assoc,
    joinDensity_drift hb hc, ← mul_assoc]

end KPZ.LocalTest

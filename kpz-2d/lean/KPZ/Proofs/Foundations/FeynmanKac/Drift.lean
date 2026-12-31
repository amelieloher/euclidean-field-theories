module

public import KPZ.Proofs.Foundations.FeynmanKac.PiSplit

/-!
# The drift cancels from the joining density

`p_t(y-x-tα) · p_s(z-x) p_{t-s}(y-z) / p_t(y-x) = p_s(z-x-sα) · p_{t-s}(y-z-(t-s)α)`
(Gaussian exponent identity), the step of the proof of Lemma 8.4 that turns the
joining density of `BridgeSplit` into the product of the two drifted heat kernels.
-/

open MeasureTheory KPZ
open scoped ENNReal

namespace KPZ.Foundations.FeynmanKac

private theorem heat_drift (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y z α : Plane) :
    heatKernel (a + b) (y - x - (a + b) • α) *
        (heatKernel a (z - x) * heatKernel b (y - z) / heatKernel (a + b) (y - x)) =
      heatKernel a (z - x - a • α) * heatKernel b (y - z - b • α) := by
  have hab : 0 < a + b := add_pos ha hb
  have hπ := Real.pi_pos
  unfold heatKernel
  have hexp : Real.exp (-‖y - x - (a + b) • α‖ ^ 2 / (2 * (a + b))) *
      (Real.exp (-‖z - x‖ ^ 2 / (2 * a)) * Real.exp (-‖y - z‖ ^ 2 / (2 * b)) /
        Real.exp (-‖y - x‖ ^ 2 / (2 * (a + b)))) =
      Real.exp (-‖z - x - a • α‖ ^ 2 / (2 * a)) * Real.exp (-‖y - z - b • α‖ ^ 2 / (2 * b)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  calc _ = ((2 * Real.pi * (a + b))⁻¹ *
        ((2 * Real.pi * a)⁻¹ * (2 * Real.pi * b)⁻¹ / (2 * Real.pi * (a + b))⁻¹)) *
      (Real.exp (-‖y - x - (a + b) • α‖ ^ 2 / (2 * (a + b))) *
      (Real.exp (-‖z - x‖ ^ 2 / (2 * a)) * Real.exp (-‖y - z‖ ^ 2 / (2 * b)) /
        Real.exp (-‖y - x‖ ^ 2 / (2 * (a + b))))) := by ring
    _ = ((2 * Real.pi * a)⁻¹ * (2 * Real.pi * b)⁻¹) *
      (Real.exp (-‖z - x - a • α‖ ^ 2 / (2 * a)) * Real.exp (-‖y - z - b • α‖ ^ 2 / (2 * b))) := by
      rw [hexp]
      congr 1
      field_simp
    _ = _ := by ring

/-- The drift cancels from the joining density of `n` bridges. -/
public theorem drift_joinDensity {n : ℕ} {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (α : Fin n → Plane) (x y z : Fin n → Plane) :
    (∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) * joinDensityPi 0 s t x y z =
      (∏ i, ENNReal.ofReal (heatKernel s (z i - x i - s • α i))) *
        ∏ i, ENNReal.ofReal (heatKernel (t - s) (y i - z i - (t - s) • α i)) := by
  rw [joinDensityPi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb : 0 < t - s := sub_pos.mpr hst
  have h := heat_drift s (t - s) hs hb (x i) (y i) (z i) (α i)
  rw [add_sub_cancel] at h
  have hpos : ∀ (u : ℝ) (v : Plane), 0 < u → 0 ≤ heatKernel u v := fun u v hu => by
    unfold heatKernel
    have := Real.pi_pos
    positivity
  have h0 : 0 ≤ heatKernel t (y i - x i - t • α i) := hpos _ _ (hs.trans hst)
  simp only [joinDensity, sub_zero]
  rw [← ENNReal.ofReal_mul h0, h, ENNReal.ofReal_mul (hpos _ _ hs)]

end KPZ.Foundations.FeynmanKac

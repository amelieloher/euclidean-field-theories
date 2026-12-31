module

public import KPZ.Defs.Plane
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar heat kernel identities

The Gaussian normalization and convolution for the difference of two free
particles in Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ

public theorem resolvent_measurable_heatKernel :
    Measurable (fun z : ℝ × Plane => heatKernel z.1 z.2) := by
  unfold heatKernel
  fun_prop

public theorem resolvent_heatKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (x : Plane) :
    0 ≤ heatKernel s x := by
  unfold heatKernel
  positivity

private theorem resolvent_gaussian_coords (b : ℝ) (x : Fin 2 → ℝ) :
    Real.exp (-b * ‖WithLp.toLp 2 x‖ ^ 2) =
      ∏ i : Fin 2, Real.exp (-b * (x i) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]

public theorem resolvent_lintegral_heatKernel {s : ℝ} (hs : 0 < s) :
    (∫⁻ x, ENNReal.ofReal (heatKernel s x)) = 1 := by
  let b := (2 * s)⁻¹
  let c := (2 * Real.pi * s)⁻¹
  have hb : 0 < b := by positivity
  have hnorm (x : Plane) : heatKernel s x = c * Real.exp (-b * ‖x‖ ^ 2) := by
    unfold heatKernel
    congr 2
    dsimp only [b]
    ring
  have hin : Integrable (fun x : Plane => Real.exp (-b * ‖x‖ ^ 2)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    change Integrable (fun x : Fin 2 → ℝ => Real.exp (-b * ‖WithLp.toLp 2 x‖ ^ 2))
    simp_rw [resolvent_gaussian_coords]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hb)
  have hi : Integrable (heatKernel s) := by
    exact (hin.const_mul c).congr (ae_of_all _ fun x => (hnorm x).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (resolvent_heatKernel_nonneg hs.le))]
  have heq : heatKernel s = fun x => c * Real.exp (-b * ‖x‖ ^ 2) := funext hnorm
  rw [heq]
  rw [integral_const_mul, ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp_rw [resolvent_gaussian_coords]
  rw [integral_fintype_prod_volume_eq_pow (fun u : ℝ => Real.exp (-b * u ^ 2)),
    Fintype.card_fin, integral_gaussian,
    Real.sq_sqrt (by positivity)]
  have he : c * (Real.pi / b) = 1 := by
    dsimp only [c, b]
    field_simp
  rw [he, ENNReal.ofReal_one]

private theorem resolvent_heatKernel_two_id {s : ℝ} (hs : 0 < s) (x z : Plane) :
    heatKernel s x * heatKernel s (x - z) =
      heatKernel (2 * s) z * heatKernel (s / 2) (x - (1 / 2 : ℝ) • z) := by
  have hn : ‖x‖ ^ 2 + ‖x - z‖ ^ 2 =
      ‖z‖ ^ 2 / 2 + 2 * ‖x - (1 / 2 : ℝ) • z‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (x 0) ^ 2 + (x 1) ^ 2 + ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2) =
      ((z 0) ^ 2 + (z 1) ^ 2) / 2 +
        2 * ((x 0 - (1 / 2 : ℝ) * z 0) ^ 2 + (x 1 - (1 / 2 : ℝ) * z 1) ^ 2)
    ring
  simp only [heatKernel]
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((2 * Real.pi * (2 * s))⁻¹),
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  · rw [← mul_inv, ← mul_inv]
    congr 1
    ring
  · congr 1
    field_simp
    linarith only [hn]

public theorem resolvent_heatKernel_difference {s : ℝ} (hs : 0 < s) (z : Plane) :
    (∫⁻ x, ENNReal.ofReal (heatKernel s x * heatKernel s (x - z))) =
      ENNReal.ofReal (heatKernel (2 * s) z) := by
  simp_rw [resolvent_heatKernel_two_id hs,
    ENNReal.ofReal_mul (resolvent_heatKernel_nonneg (by positivity : 0 ≤ 2 * s) z)]
  rw [lintegral_const_mul _ (by
    exact ENNReal.measurable_ofReal.comp (resolvent_measurable_heatKernel.comp
      (measurable_const.prodMk (measurable_id.sub_const _))))]
  have hshift :
      (∫⁻ x, ENNReal.ofReal (heatKernel (s / 2) (x - (1 / 2 : ℝ) • z))) =
        ∫⁻ x, ENNReal.ofReal (heatKernel (s / 2) x) := by
    exact lintegral_add_right_eq_self (μ := volume)
      (fun x => ENNReal.ofReal (heatKernel (s / 2) x)) (-((1 / 2 : ℝ) • z))
  rw [hshift, resolvent_lintegral_heatKernel (by positivity : 0 < s / 2), mul_one]

end KPZ

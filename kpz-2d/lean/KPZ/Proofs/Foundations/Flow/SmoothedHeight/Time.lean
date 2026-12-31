module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Spatial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Time differentiation of planar heat averages

The radial Gaussian parameter is `b = 1/(2s)`. Its derivative under the integral inserts
the squared distance. Differentiating the prefactor gives the term `-1/s` in
Section 6.1.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace KPZ.Foundations.HeightHeat

private theorem shifted_gaussian_integrable {b : ℝ} (hb : 0 < b) (x : Plane) :
    Integrable (fun y : Plane => Real.exp (-b * ‖x - y‖ ^ 2)) := by
  simpa only [← norm_neg (x - _), neg_sub] using (integrable_gaussian hb).comp_sub_right x

private theorem hasDerivAt_radial {b : ℝ} (hb : 0 < b) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (x : Plane) :
    HasDerivAt (fun a : ℝ => ∫ y, Real.exp (-a * ‖x - y‖ ^ 2) * g y)
      (∫ y, -(‖x - y‖ ^ 2) * (Real.exp (-b * ‖x - y‖ ^ 2) * g y)) b := by
  let F (a : ℝ) (y : Plane) := Real.exp (-a * ‖x - y‖ ^ 2) * g y
  let D (a : ℝ) (y : Plane) := -(‖x - y‖ ^ 2) * F a y
  have hBm : 0 ≤ B := (abs_nonneg (g 0)).trans (hB 0)
  have hFm (a : ℝ) : Measurable (F a) := by unfold F; fun_prop
  have hDm (a : ℝ) : Measurable (D a) := by unfold D; fun_prop
  have hFi : Integrable (F b) := by
    refine ((shifted_gaussian_integrable hb x).mul_const B).mono'
      (hFm b).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le
  have hdi (a : ℝ) (y : Plane) : HasDerivAt (fun q => F q y) (D a y) a := by
    have hd := ((hasDerivAt_id a).neg.mul_const (‖x - y‖ ^ 2)).exp.mul_const (g y)
    change HasDerivAt (fun q : ℝ => Real.exp (-q * ‖x - y‖ ^ 2) * g y) _ a at hd
    apply hd.congr_deriv
    simp only [D, F, Pi.neg_apply, id_eq]
    ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (s := Ioi (b / 2))
    (bound := fun y => ((b / 4)⁻¹ * B) * Real.exp (-(b / 4) * ‖x - y‖ ^ 2))
    (Ioi_mem_nhds (by linarith only [hb])) (Eventually.of_forall fun a => (hFm a).aestronglyMeasurable)
    hFi (hDm b).aestronglyMeasurable ?_
    ((shifted_gaussian_integrable (show 0 < b / 4 by positivity) x).const_mul _)
    (ae_of_all _ fun y a _ => hdi a y)).2
  refine ae_of_all _ fun y a ha => ?_
  have hba : b / 2 ≤ a := ha.le
  let q := ‖x - y‖ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : q ≤ (b / 4)⁻¹ * Real.exp (b / 4 * q) := by
    have he := (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans
      (Real.add_one_le_exp (b / 4 * q))
    simpa only [← mul_assoc, inv_mul_cancel₀ (show b / 4 ≠ 0 by positivity), one_mul] using
      mul_le_mul_of_nonneg_left he (show 0 ≤ (b / 4)⁻¹ by positivity)
  have hexp : Real.exp (-a * q) ≤ Real.exp (-(b / 2) * q) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hba) hq)
  dsimp only [D, F]
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hq, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ((b / 4)⁻¹ * Real.exp (b / 4 * q)) * (Real.exp (-(b / 2) * q) * B) :=
      mul_le_mul hq' (mul_le_mul hexp (hB y) (abs_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by positivity)
    _ = ((b / 4)⁻¹ * B) * (Real.exp (b / 4 * q) * Real.exp (-(b / 2) * q)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

public theorem heatAverage_time_deriv {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (x : Plane) :
    HasDerivAt (fun t => heatAverage t g x)
      (heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x / (2 * s ^ 2) -
        heatAverage s g x / s) s := by
  let b (t : ℝ) := (2 * t)⁻¹
  let A (t : ℝ) := (2 * Real.pi * t)⁻¹
  let W (a : ℝ) := ∫ y, Real.exp (-a * ‖x - y‖ ^ 2) * g y
  have hb : 0 < b s := by dsimp [b]; positivity
  have hb' : HasDerivAt b (-(2 * s ^ 2)⁻¹) s := by
    have h := (hasDerivAt_inv (show 2 * s ≠ 0 by positivity)).comp s
      ((hasDerivAt_id s).const_mul 2)
    apply h.congr_deriv
    field_simp
  have hA : HasDerivAt A (-(A s / s)) s := by
    have h := (hasDerivAt_inv (show 2 * Real.pi * s ≠ 0 by positivity)).comp s
      ((hasDerivAt_id s).const_mul (2 * Real.pi))
    apply h.congr_deriv
    dsimp only [A]
    field_simp
  have hw := (hasDerivAt_radial hb hm hB x).comp s hb'
  change HasDerivAt (fun t => W (b t)) _ s at hw
  have he (t : ℝ) (y : Plane) : heatKernel t (x - y) =
      A t * Real.exp (-b t * ‖x - y‖ ^ 2) := by
    unfold heatKernel A b
    congr 2
    ring
  have hrep (t : ℝ) : heatAverage t g x = A t * W (b t) := by
    unfold heatAverage W
    simp_rw [he, mul_assoc, integral_const_mul]
  have hmoment : heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x =
      -(A s * ∫ y, -(‖x - y‖ ^ 2) * (Real.exp (-b s * ‖x - y‖ ^ 2) * g y)) := by
    unfold heatAverage
    rw [← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [he, ← norm_neg (y - x), neg_sub]
    ring
  rw [funext hrep, hmoment, hrep s]
  apply (hA.mul hw).congr_deriv
  ring

end KPZ.Foundations.HeightHeat

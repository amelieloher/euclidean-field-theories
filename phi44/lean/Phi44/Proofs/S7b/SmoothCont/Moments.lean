module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.Shift.ModeExistence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! Exponential moments with a prefactor uniform under the linear tilt
in the conditional law at paper line 1547. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothCont

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem norm_sq_le_sum_sq (z : X → ℝ) : ‖z‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
  have hs : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖z‖ ≤ Real.sqrt (∑ i, z i ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hs)

/-- Uniform moments about the minimum, and an exponential price for
moving the minimum away from the origin. -/
public theorem gibbs_moment_bound (hGibbs : GibbsLaw.ExpMoments.Stmt)
    {c : ℝ} (hc : 0 < c) (M a : ℝ) (hM : 0 < M) (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (W : (X → ℝ) → ℝ), ContDiff ℝ 2 W → HessianGE c W →
      (∀ z, ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ M) →
      (∫ z, Real.exp (a * ‖z‖) ∂gibbsLaw W) ≤ B * Real.exp ((2 * a / c) * ‖fderiv ℝ W 0‖) := by
  let g (m : ℝ) (z : X → ℝ) := Real.exp (-m * ∑ x, z x ^ 2)
  have hg (m : ℝ) (hm : 0 < m) : Integrable (g m) := by
    simp only [g, Finset.mul_sum, Real.exp_sum]
    exact Integrable.fintype_prod (μ := fun _ : X => volume)
      (fun _ => integrable_exp_neg_mul_sq (show 0 < m by positivity))
  let Z : ℝ := ∫ z, g M z
  have hZ : 0 < Z := integral_exp_pos (hg M hM)
  let A : ℝ := Real.exp (a ^ 2 / c) * ∫ z, g (c / 4) z
  have hA : 0 ≤ A := mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ => Real.exp_nonneg _)
  refine ⟨A / Z, div_nonneg hA hZ.le, fun W hW hH hB => ?_⟩
  obtain ⟨q, hq⟩ := shift_minimizer hc hW hH
  have hdq : fderiv ℝ W q = 0 := ((show IsMinOn W Set.univ q from fun z _ => hq z).isLocalMin
    (by simp)).fderiv_eq_zero
  have hqnorm : ‖q‖ ≤ 2 / c * ‖fderiv ℝ W 0‖ := by
    have hl := shift_tangent_lower hW hH q
    have hlin := (fderiv ℝ W 0).le_opNorm q
    rw [Real.norm_eq_abs] at hlin
    have hneg := (neg_le_abs _).trans hlin
    have hquad := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq q) (half_pos hc).le
    have hm := hq 0
    by_cases hz : ‖q‖ = 0
    · rw [hz]; positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    have hc' : c * (2 / c * ‖fderiv ℝ W 0‖) = 2 * ‖fderiv ℝ W 0‖ := by
      field_simp
    apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc, ← mul_assoc, hc']
    nlinarith only [hl, hneg, hquad, hm]
  let V : (X → ℝ) → ℝ := fun z => W (q + z) - W q
  have hV : ContDiff ℝ 2 V := (hW.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hp (x : X) : sitePartial x V = fun z => sitePartial x W (q + z) := by
    funext z
    simp only [V, sitePartial, fderiv_sub_const, fderiv_comp_add_left]
  have hp2 (x y : X) (z : X → ℝ) :
      sitePartial x (sitePartial y V) z = sitePartial x (sitePartial y W) (q + z) := by
    rw [hp y]
    change fderiv ℝ (fun t => sitePartial y W (q + t)) z _ = fderiv ℝ (sitePartial y W) (q + z) _
    rw [fderiv_comp_add_left]
  have hHV : HessianGE c V := by
    intro z f
    simpa only [hp2] using hH (q + z) f
  have hV0 : fderiv ℝ V 0 = 0 := by
    simp only [V, fderiv_sub_const, fderiv_comp_add_left, add_zero, hdq]
  have hlo (z : X → ℝ) : (c / 2) * ∑ x, z x ^ 2 ≤ V z := by
    simpa [V, hV0] using shift_tangent_lower hV hHV z
  have hdf : Differentiable ℝ (fderiv ℝ W) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hLip (t : X → ℝ) :
      ‖fderiv ℝ W t - fderiv ℝ W q‖ ≤ M * ‖t - q‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set (X → ℝ))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdf z) (fun z _ => hB z) (Set.mem_univ q) (Set.mem_univ t)
  have hup (z : X → ℝ) : V z ≤ M * ‖z‖ ^ 2 := by
    have hB' (t : X → ℝ) (ht : t ∈ Metric.closedBall q ‖z‖) :
        ‖fderiv ℝ W t‖ ≤ M * ‖z‖ := by
      have hh := hLip t
      rw [hdq, sub_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ht hM.le)
    have hh := (convex_closedBall q ‖z‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun t _ => hW.differentiable (by norm_num) t) hB' (x := q) (y := q + z)
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])
    have he : ‖q + z - q‖ = ‖z‖ := by rw [add_sub_cancel_left]
    rw [he] at hh
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, V, pow_two, mul_assoc] using hh)
  have hDW := (hGibbs X W c hc hW hH).1
  have hDV := (hGibbs X V c hc hV hHV).1
  have hden : Z ≤ ∫ z, Real.exp (-V z) :=
    integral_mono (hg M hM) hDV.1 fun z =>
      Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg ((hup z).trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hM.le)))
  have ht (z : X → ℝ) : a * ‖z‖ ≤ a ^ 2 / c + (c / 4) * ∑ x, z x ^ 2 := by
    have he : c * (a ^ 2 / c) = a ^ 2 := by field_simp
    have hh := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) (show 0 ≤ c / 4 by positivity)
    apply le_of_mul_le_mul_left _ hc
    have hh' := mul_le_mul_of_nonneg_left hh hc.le
    rw [mul_add, he]
    nlinarith only [sq_nonneg (a - c / 2 * ‖z‖), hh']
  have hN : Integrable (fun z => Real.exp (-W z + a * ‖z‖)) :=
    (integrable_tilted_iff hDW.1 (fun z => Real.exp (a * ‖z‖))).mp
      ((hGibbs X W c hc hW hH).2.2 a) |>.congr
        (ae_of_all _ fun z => by simp only [smul_eq_mul, ← Real.exp_add])
  have hNC : Integrable (fun z => Real.exp (-V z + a * ‖q + z‖)) := by
    apply ((hg (c / 4) (by positivity)).const_mul (Real.exp (a * ‖q‖) * Real.exp (a ^ 2 / c))).mono'
    · exact (Real.continuous_exp.comp (hV.continuous.neg.add
        ((continuous_const.add continuous_id).norm.const_mul a))).aestronglyMeasurable
    · apply ae_of_all
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (norm_add_le q z) ha
      linarith only [hh, hlo z, ht z]
  have hnum : (∫ z, Real.exp (-V z + a * ‖q + z‖)) ≤ Real.exp (a * ‖q‖) * A := by
    rw [show Real.exp (a * ‖q‖) * A = (Real.exp (a * ‖q‖) * Real.exp (a ^ 2 / c)) *
        ∫ z, g (c / 4) z by simp only [A, mul_assoc], ← integral_const_mul]
    apply integral_mono hNC ((hg (c / 4) (by positivity)).const_mul _)
    intro z
    change Real.exp _ ≤ (Real.exp (a * ‖q‖) * Real.exp (a ^ 2 / c)) * Real.exp _
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left (norm_add_le q z) ha
    linarith only [hh, hlo z, ht z]
  have hratio : (∫ z, Real.exp (a * ‖z‖) ∂gibbsLaw W) =
      (∫ z, Real.exp (-V z + a * ‖q + z‖)) / ∫ z, Real.exp (-V z) := by
    rw [gibbsLaw, integral_exp_tilted]
    have hn : (∫ z, Real.exp (-V z + a * ‖q + z‖)) =
        Real.exp (W q) * ∫ z, Real.exp (-W z + a * ‖z‖) := by
      rw [← integral_const_mul]
      conv_rhs => rw [← integral_add_left_eq_self (fun z : X → ℝ =>
        Real.exp (W q) * Real.exp (-W z + a * ‖z‖)) q (μ := volume)]
      apply integral_congr_ae
      filter_upwards with z
      rw [← Real.exp_add]
      congr 1
      simp only [V]
      ring
    have hd : (∫ z, Real.exp (-V z)) = Real.exp (W q) * ∫ z, Real.exp (-W z) := by
      rw [← integral_const_mul]
      conv_rhs => rw [← integral_add_left_eq_self (fun z : X → ℝ =>
        Real.exp (W q) * Real.exp (-W z)) q (μ := volume)]
      apply integral_congr_ae
      filter_upwards with z
      rw [← Real.exp_add]
      congr 1
      simp only [V]
      ring
    rw [hn, hd, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rfl
  rw [hratio]
  calc
    _ ≤ (Real.exp (a * ‖q‖) * A) / Z :=
      div_le_div_of_nonneg_right hnum hDV.2.le |>.trans
        (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) hA) hZ hden)
    _ = A / Z * Real.exp (a * ‖q‖) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hA hZ.le)
      apply Real.exp_le_exp.mpr
      calc
        a * ‖q‖ ≤ a * (2 / c * ‖fderiv ℝ W 0‖) := mul_le_mul_of_nonneg_left hqnorm ha
        _ = _ := by ring

end Phi44.Proofs.SmoothCont

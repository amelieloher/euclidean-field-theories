module

public import KPZ.Statements.Foundations.SemiconvexLaplace
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The finite-temperature Laplace bounds at a cut

The upper bound follows the disk decomposition in Step 2 of the proof of Lemma 11.2.
For the lower bound we pair opposite displacements about the maximizer and
integrate the resulting Gaussian bound over the whole plane.
-/

open MeasureTheory Set Metric

namespace KPZ.Foundations

private theorem laplaceGaussianMass (b : ℝ) (hb : 0 < b) (x₀ : Plane) :
    (∫ x : Plane, Real.exp (-b * ‖x - x₀‖ ^ 2)) = Real.pi / b := by
  rw [integral_sub_right_eq_self (fun x : Plane => Real.exp (-b * ‖x‖ ^ 2)) x₀,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hd : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hd]
  norm_num

private theorem laplaceGaussianIntegrable (b : ℝ) (hb : 0 < b) (x₀ : Plane) :
    Integrable (fun x : Plane => Real.exp (-b * ‖x - x₀‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [laplaceGaussianMass b hb x₀]
  positivity

private theorem laplaceMidpoint {T A : ℝ} (hA : 0 < A) {ψ : Plane → ℝ}
    (hc : ConvexOn ℝ univ (fun x => ψ x + 2 * T * ‖x‖ ^ 2)) (x z : Plane) :
    2 * (Real.exp (A * ψ x) * Real.exp (-(2 * A * T) * ‖z‖ ^ 2)) ≤
      Real.exp (A * ψ (x + z)) + Real.exp (A * ψ (x - z)) := by
  have hmid : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (x - z) = x := by
    module
  have h := hc.2 (mem_univ (x + z)) (mem_univ (x - z))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [hmid] at h
  simp only [smul_eq_mul] at h
  have hn := parallelogram_law_with_norm ℝ x z
  have hψ : A * ψ x + -(2 * A * T) * ‖z‖ ^ 2 ≤
      (A * ψ (x + z) + A * ψ (x - z)) / 2 := by
    have hnorm := congrArg (fun y : ℝ => A * T * y) hn
    have hweighted := mul_le_mul_of_nonneg_left h hA.le
    linarith only [hweighted, hnorm]
  have he := (convexOn_exp.2 (mem_univ (A * ψ (x + z))) (mem_univ (A * ψ (x - z)))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
  simp only [smul_eq_mul] at he
  have he' := (Real.exp_le_exp.mpr hψ).trans
    (show Real.exp ((A * ψ (x + z) + A * ψ (x - z)) / 2) ≤ _ by
      convert he using 2; ring)
  rw [Real.exp_add] at he'
  linarith only [he']

/-- The attained maximum and the two Laplace bounds. -/
public theorem semiconvexLaplace : SemiconvexLaplace.Stmt := by
  intro T A r κ N hT hA hr hr2 hκ hN ψ x₀ hc htail
  have hc' : Continuous (fun x : Plane => ψ x + 2 * T * ‖x‖ ^ 2) := by
    simpa only [interior_univ, continuousOn_univ] using hc.continuousOn_interior
  have hψ : Continuous ψ := by
    convert hc'.sub (show Continuous (fun x : Plane => 2 * T * ‖x‖ ^ 2) by fun_prop)
      using 1
    ext x
    dsimp
    ring
  let D := closedBall x₀ N
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have hx₀ : x₀ ∈ D := mem_closedBall_self (by linarith)
  have houtside (x : Plane) (hx : x ∉ D) : N ≤ ‖x - x₀‖ :=
    le_of_lt (lt_of_not_ge (fun h => hx (by rwa [mem_closedBall, dist_eq_norm])))
  obtain ⟨x₁, hx₁, hmaxD⟩ := (isCompact_closedBall x₀ N).exists_isMaxOn ⟨x₀, hx₀⟩
    hψ.continuousOn
  have hmax (x : Plane) : ψ x ≤ ψ x₁ := by
    by_cases hx : x ∈ D
    · exact hmaxD hx
    · exact (htail x (houtside x hx)).trans
        ((sub_le_self _ (by positivity)).trans (hmaxD hx₀))
  let C := Real.exp (A * ψ x₁)
  let F := fun x => Real.exp (A * ψ x)
  let G := fun x : Plane => Real.exp (-(A * κ) * ‖x - x₀‖ ^ 2)
  have hG : Integrable G := laplaceGaussianIntegrable _ (mul_pos hA hκ) _
  have hDfinite : volume D ≠ ⊤ := (isCompact_closedBall x₀ N).measure_ne_top
  have hconst : Integrable (D.indicator (fun _ => C)) (volume : Measure Plane) :=
    (integrable_indicator_iff hD).2 (integrableOn_const hDfinite)
  have hdom (x : Plane) : F x ≤ D.indicator (fun _ => C) x + C * G x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax x) hA.le)).trans
        (le_add_of_nonneg_right (by dsimp [C, G]; positivity))
    · rw [indicator_of_notMem hx, zero_add]
      dsimp [F, C, G]
      rw [← Real.exp_add, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left ((htail x (houtside x hx)).trans
        (sub_le_sub_right (hmax x₀) _)) hA.le
      linarith only [h]
  have hdomInt := hconst.add (hG.const_mul C)
  have hF : Integrable F := hdomInt.mono'
    (show Continuous F by dsimp [F]; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hdom x)
  have hupper : (∫ x, F x) ≤ C * (Real.pi * (N ^ 2 + 1 / (A * κ))) := by
    calc
      _ ≤ ∫ x, (D.indicator (fun _ => C) x + C * G x) :=
        integral_mono hF hdomInt hdom
      _ = _ := by
        rw [integral_add hconst (hG.const_mul C), integral_indicator_const C hD,
          integral_const_mul, laplaceGaussianMass _ (mul_pos hA hκ) x₀]
        simp only [measureReal_def, D, EuclideanSpace.volume_closedBall_fin_two, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_pow]
        rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]
        ring
  have hshift : Integrable (fun z : Plane => F (x₁ + z)) := hF.comp_add_left x₁
  have hreflect : Integrable (fun z : Plane => F (x₁ - z)) := hF.comp_sub_left x₁
  let L := fun z : Plane => Real.exp (-(2 * A * T) * ‖z‖ ^ 2)
  have hmass : (∫ z, L z) = Real.pi / (2 * A * T) := by
    simpa only [L, sub_zero] using laplaceGaussianMass _ (by positivity) (0 : Plane)
  have hL : Integrable L := by
    simpa only [L, sub_zero] using laplaceGaussianIntegrable _ (by positivity) (0 : Plane)
  have hlower : (2 * C) * (Real.pi / (2 * A * T)) ≤ 2 * (∫ x, F x) := by
    calc
      _ = ∫ z, (2 * C) * L z := by rw [integral_const_mul, hmass]
      _ ≤ ∫ z, (F (x₁ + z) + F (x₁ - z)) := by
        apply integral_mono (hL.const_mul _) (hshift.add hreflect)
        intro z
        simpa only [L, C, F, mul_assoc, Pi.add_apply] using laplaceMidpoint hA hc x₁ z
      _ = _ := by
        rw [integral_add hshift hreflect, integral_add_left_eq_self,
          integral_sub_left_eq_self, two_mul]
  have hscaled : C ≤ r ^ 2 * (∫ x, F x) := by
    have h := mul_le_mul_of_nonneg_left hlower (sq_nonneg r)
    rw [hr2] at h
    have he : T * A * (2 * C * (Real.pi / (2 * A * T))) = C * Real.pi := by
      field_simp
    rw [he, ← hr2] at h
    have hπ : 2 * C ≤ C * Real.pi := by
      have := mul_le_mul_of_nonneg_left (show 2 ≤ Real.pi by linarith [Real.pi_gt_three])
        (show 0 ≤ C by dsimp [C]; positivity)
      nlinarith only [this]
    linarith only [h, hπ]
  have hC : 0 < C := Real.exp_pos _
  have hscaledPos := hC.trans_le hscaled
  have hI : 0 < ∫ x, F x := pos_of_mul_pos_right hscaledPos (sq_nonneg r)
  refine ⟨hF, hI, x₁, hmax, ?_, ?_⟩
  · have h := Real.log_le_log hC hscaled
    rw [show C = Real.exp (A * ψ x₁) by rfl, Real.log_exp] at h
    have hzero : (0 : ℝ) ≤ Real.log (r ^ 2 * (∫ x, F x)) / A - ψ x₁ := by
      rw [sub_nonneg, le_div_iff₀ hA]
      linarith only [h]
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hA.le).trans hzero
  · have h := mul_le_mul_of_nonneg_left hupper (sq_nonneg r)
    have he : r ^ 2 * (C * (Real.pi * (N ^ 2 + 1 / (A * κ)))) =
        C * (Real.pi * r ^ 2 * (N ^ 2 + 1 / (A * κ))) := by ring
    rw [he] at h
    have hlog := Real.log_le_log hscaledPos h
    rw [Real.log_mul hC.ne' (by positivity), show C = Real.exp (A * ψ x₁) by rfl,
      Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hA.le
    rw [add_div, mul_comm A, mul_div_cancel_right₀ _ hA.ne'] at hdiv
    linarith only [hdiv]

end KPZ.Foundations

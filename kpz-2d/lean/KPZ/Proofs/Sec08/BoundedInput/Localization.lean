module

public import KPZ.Defs.Growth
import KPZ.Proofs.Sec08.BoundedInput.Gaussian
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Localization of the common-input integral in Lemma 8.11, Steps 3 and 4. -/

open Filter MeasureTheory Set

namespace KPZ.BoundedInputProof

open Foundations.HeightHeat

/-- Two integrals against the same normalized input are comparable on the disk
that captures at least half the mass of each. -/
public theorem localized_log_increment {t r h θ Λ : ℝ} (ht : 1 ≤ t) (hr : 0 < r)
    (hh : h = r ^ 2 / t) (hh1 : 1 ≤ h) (hθ : 1 ≤ θ) (hΛ : 0 ≤ Λ)
    (hlog : Real.log (t + 1) ≤ 3 * h) {g : Plane → ℝ} (hg : Measurable g)
    {B : ℝ} (hgB : ∀ x, g x ≤ B)
    (hsmooth : smoothedHeight (4 * t) g 0 - smoothedHeight 1 g 0 ≤
      5001 * h * (1 + Λ ^ (20 / 11 : ℝ)))
    {Q : Plane → Plane → ℝ} (hQm : ∀ y, Measurable (fun x => Q x y))
    (hQ : ∀ x y, ‖y‖ ≤ 4 * r → |Q x y| ≤ h * θ * (1 + ‖x‖ / r))
    {y : Plane} (hy : ‖y‖ ≤ 4 * r) :
    let I (z : Plane) := ∫ x, heatKernel (t + 1) (z - x) *
      Real.exp (Q x z) * Real.exp (g x - smoothedHeight 1 g 0)
    0 < I y ∧ 0 < I 0 ∧
    |Real.log (I y) - Real.log (I 0)| ≤
      11 * h * θ * (1 + 1024 * (θ + Λ ^ (10 / 11 : ℝ))) := by
  let ρ := 1024 * (θ + Λ ^ (10 / 11 : ℝ))
  have hh0 := zero_lt_one.trans_le hh1
  have ht0 := zero_lt_one.trans_le ht
  have hθ0 := zero_lt_one.trans_le hθ
  have ht1 : 0 < t + 1 := by positivity
  have ht4 : 0 < 4 * t := by positivity
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  let w (z x : Plane) := heatKernel (t + 1) (z - x) *
      Real.exp (Q x z) * Real.exp (g x - smoothedHeight 1 g 0)
  let I (z : Plane) := ∫ x, w z x
  let U (s : ℝ) (x : Plane) := heatKernel s (0 - x) * Real.exp (g x - smoothedHeight 1 g 0)
  have hU {s : ℝ} (hs : 0 < s) : Integrable (U s) :=
    average_integrable hs (hg.sub measurable_const) (fun x => sub_le_sub_right (hgB x) _) 0
  have hIU {s : ℝ} (hs : 0 < s) :
      ∫ x, U s x = Real.exp (smoothedHeight s g 0 - smoothedHeight 1 g 0) := by
    dsimp only [U]
    simp_rw [Real.exp_sub, ← mul_div_assoc]
    rw [integral_div]
    simp only [smoothedHeight, Real.exp_log (average_pos hs hg hgB 0)]
  have hw (z x : Plane) : 0 < w z x := mul_pos
    (mul_pos (kernel_pos ht1 _) (Real.exp_pos _)) (Real.exp_pos _)
  have hb (z : Plane) (hz : ‖z‖ ≤ 4 * r) (x : Plane) :
      Real.exp (-(3 + 100) * h * θ ^ 2) * U 1 x ≤ w z x ∧
      w z x ≤ Real.exp (100 * h * θ ^ 2 - ‖x‖ ^ 2 / (32 * t)) * U (4 * t) x := by
    have H := perturbed_gaussian ht hr hh hh1 hθ (by norm_num : (0 : ℝ) ≤ 3) hlog hz (hQ x z hz)
    have hK (s : ℝ) : heatKernel s (0 - x) = heatKernel s x := by simp only [heatKernel, zero_sub, norm_neg]
    simpa only [w, U, ← mul_assoc, hK] using And.intro
      (mul_le_mul_of_nonneg_right H.1 (Real.exp_pos (g x - smoothedHeight 1 g 0)).le)
      (mul_le_mul_of_nonneg_right H.2 (Real.exp_pos (g x - smoothedHeight 1 g 0)).le)
  have hUw (x : Plane) : 0 ≤ U (4 * t) x :=
    (mul_pos (kernel_pos ht4 _) (Real.exp_pos _)).le
  have hwi (z : Plane) (hz : ‖z‖ ≤ 4 * r) : Integrable (w z) := by
    refine ((hU ht4).const_mul (Real.exp (100 * h * θ ^ 2))).mono' (?_) (ae_of_all _ fun x => ?_)
    · have hkernel : Measurable (fun x : Plane => heatKernel (t + 1) (z - x)) := by
        unfold heatKernel
        fun_prop
      exact ((hkernel.mul (Real.measurable_exp.comp (hQm z))).mul
        (Real.measurable_exp.comp (hg.sub measurable_const))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hw z x).le]
      exact (hb z hz x).2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (sub_le_self _ (by positivity))) (hUw x))
  have hilower (z : Plane) (hz : ‖z‖ ≤ 4 * r) : Real.exp (-(3 + 100) * h * θ ^ 2) ≤ I z := by
    have H := integral_mono ((hU one_pos).const_mul (Real.exp (-(3 + 100) * h * θ ^ 2)))
      (hwi z hz) (fun x => (hb z hz x).1)
    rw [integral_const_mul, hIU one_pos, sub_self, Real.exp_zero, mul_one] at H
    exact H
  have hIpos (z : Plane) (hz : ‖z‖ ≤ 4 * r) : 0 < I z :=
    (Real.exp_pos _).trans_le (hilower z hz)
  let disk : Set Plane := {x | ‖x‖ ≤ ρ * r}
  have hDisk : MeasurableSet disk := measurableSet_le continuous_norm.measurable measurable_const
  have hSq : (Λ ^ (10 / 11 : ℝ)) ^ 2 = Λ ^ (20 / 11 : ℝ) := by
    rw [← Real.rpow_two (Λ ^ (10 / 11 : ℝ)), ← Real.rpow_mul hΛ]
    norm_num
  have hρsq : 100 * θ ^ 2 - ρ ^ 2 / 32 + 5001 * (1 + Λ ^ (20 / 11 : ℝ)) ≤
      -(3 + 100) * θ ^ 2 - 1 := by
    have hθsq : 1 ≤ θ ^ 2 := one_le_pow₀ hθ
    dsimp only [ρ]
    rw [← hSq]
    nlinarith only [hθsq, sq_nonneg (Λ ^ (10 / 11 : ℝ)),
      mul_nonneg hθ0.le (Real.rpow_nonneg hΛ (10 / 11))]
  have htail (z : Plane) (hz : ‖z‖ ≤ 4 * r) :
      ∫ x in diskᶜ, w z x ≤ I z / 2 := by
    let C := Real.exp (100 * h * θ ^ 2 - h * ρ ^ 2 / 32)
    have hp (x : Plane) (hx : x ∈ diskᶜ) : w z x ≤ C * U (4 * t) x := by
      have hx' : ρ * r ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
      have hxt : h * ρ ^ 2 / 32 ≤ ‖x‖ ^ 2 / (32 * t) := by
        apply (le_div_iff₀ (by positivity : 0 < 32 * t)).2
        have he : h * ρ ^ 2 / 32 * (32 * t) = (ρ * r) ^ 2 := by rw [hh]; field_simp
        rw [he]
        exact pow_le_pow_left₀ (mul_nonneg hρ hr.le) hx' 2
      exact (hb z hz x).2.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub_left hxt _)) (hUw x))
    calc
      _ ≤ ∫ x in diskᶜ, C * U (4 * t) x :=
        setIntegral_mono_on (hwi z hz).integrableOn ((hU ht4).const_mul C).integrableOn hDisk.compl hp
      _ ≤ ∫ x, C * U (4 * t) x :=
        setIntegral_le_integral ((hU ht4).const_mul C)
          (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (hUw x))
      _ ≤ Real.exp (-(3 + 100) * h * θ ^ 2) / 2 := by
        rw [integral_const_mul, hIU ht4]
        dsimp only [C]
        rw [← Real.exp_add, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        nlinarith only [mul_le_mul_of_nonneg_left hρsq hh0.le, hsmooth, hlog2, hh1]
      _ ≤ I z / 2 := by gcongr; exact hilower z hz
  have hhalf (z : Plane) (hz : ‖z‖ ≤ 4 * r) : I z / 2 ≤ ∫ x in disk, w z x := by
    have he := setIntegral_compl hDisk (hwi z hz)
    change (∫ x in diskᶜ, w z x) = I z - (∫ x in disk, w z x) at he
    linarith only [he, htail z hz]
  have h0r : ‖(0 : Plane)‖ ≤ 4 * r := by simpa only [norm_zero] using (show 0 ≤ 4 * r by positivity)
  let hK := 10 * h * θ * (1 + ρ)
  have hlogw (z x : Plane) :
      Real.log (w z x) = Real.log (heatKernel (t + 1) (z - x)) + Q x z +
        (g x - smoothedHeight 1 g 0) := by
    dsimp only [w]
    rw [Real.log_mul (mul_ne_zero (kernel_pos ht1 _).ne' (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
      Real.log_mul (kernel_pos ht1 _).ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  have hcompare (x : Plane) (hx : x ∈ disk) :
      |Real.log (w y x) - Real.log (w 0 x)| ≤ hK := by
    have hk := log_kernel_shift ht0 hr hh hx hy
    have hK0 : heatKernel (t + 1) (0 - x) = heatKernel (t + 1) x := by
      simp only [heatKernel, zero_sub, norm_neg]
    have hxr : ‖x‖ / r ≤ ρ := (div_le_iff₀ hr).2 hx
    have hplus (z : Plane) (hz : ‖z‖ ≤ 4 * r) : |Q x z| ≤ h * θ * (1 + ρ) :=
      (hQ x z hz).trans (mul_le_mul_of_nonneg_left (add_le_add_right hxr _) (by positivity))
    rw [hlogw, hlogw, hK0]
    rw [show Real.log (heatKernel (t + 1) (y - x)) + Q x y + (g x - smoothedHeight 1 g 0) -
        (Real.log (heatKernel (t + 1) x) + Q x 0 + (g x - smoothedHeight 1 g 0)) =
        (Real.log (heatKernel (t + 1) (y - x)) - Real.log (heatKernel (t + 1) x)) +
          (Q x y - Q x 0) by ring]
    have hv := (abs_sub _ _).trans (add_le_add (hplus y hy) (hplus 0 h0r))
    refine (abs_add_le ..).trans ((add_le_add hk hv).trans ?_)
    dsimp only [hK]
    have htθ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ hh0.le)
      (show 0 ≤ 1 + ρ by positivity)
    nlinarith only [htθ]
  have hread (z z' : Plane) (hz : ‖z‖ ≤ 4 * r) (hz' : ‖z'‖ ≤ 4 * r)
      (hle : ∀ x ∈ disk, Real.log (w z x) - Real.log (w z' x) ≤ hK) :
      Real.log (I z) - Real.log (I z') ≤ hK + Real.log 2 := by
    have hp (x : Plane) (hx : x ∈ disk) : w z x ≤ Real.exp hK * w z' x := by
      have hc := (Real.exp_le_exp.mpr (hle x hx))
      rw [Real.exp_sub, Real.exp_log (hw z x), Real.exp_log (hw z' x)] at hc
      exact (div_le_iff₀ (hw z' x)).mp hc
    have hupper : I z ≤ (Real.exp hK * I z') * 2 := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp
      calc
        _ ≤ ∫ x in disk, w z x := hhalf z hz
        _ ≤ ∫ x in disk, Real.exp hK * w z' x := setIntegral_mono_on
          (hwi z hz).integrableOn ((hwi z' hz').const_mul _).integrableOn hDisk hp
        _ ≤ ∫ x, Real.exp hK * w z' x := setIntegral_le_integral ((hwi z' hz').const_mul _)
          (ae_of_all _ fun x => (mul_pos (Real.exp_pos _) (hw z' x)).le)
        _ = _ := integral_const_mul _ _
    have hl := Real.log_le_log (hIpos z hz) hupper
    rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (hIpos z' hz').ne') (by norm_num),
      Real.log_mul (Real.exp_ne_zero _) (hIpos z' hz').ne', Real.log_exp] at hl
    linarith only [hl]
  refine ⟨hIpos y hy, hIpos 0 h0r, abs_le.mpr ⟨?_, ?_⟩⟩
  all_goals
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hprod : 1 ≤ h * θ * (1 + ρ) := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hh1 hθ) (by linarith)
  · have hh' := hread 0 y h0r hy fun x hx => by linarith only [(abs_le.mp (hcompare x hx)).1]
    change -(11 * h * θ * (1 + ρ)) ≤ _
    dsimp only [hK] at hh'
    nlinarith only [hh', hprod, hlog2]
  · have hh' := hread y 0 hy h0r fun x hx => (abs_le.mp (hcompare x hx)).2
    change _ ≤ 11 * h * θ * (1 + ρ)
    dsimp only [hK] at hh'
    nlinarith only [hh', hprod, hlog2]

end KPZ.BoundedInputProof

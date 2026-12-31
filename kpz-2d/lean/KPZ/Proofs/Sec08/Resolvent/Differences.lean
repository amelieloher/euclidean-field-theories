module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import KPZ.Proofs.Common.GaussianKernels

/-!
# Free Gaussian laws of particle differences

The relative coordinate in Step 2 of the proof of Lemma 8.4 has heat time (2s). In
the distinct-pair block of that step the conditional heat
time is (3s/2), with its mean shifted by half the first difference.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem resolvent_lintegral_sub_right (F : Plane → ℝ≥0∞) (u : Plane) :
    (∫⁻ v, F (u - v)) = ∫⁻ v, F v := by
  calc
    _ = ∫⁻ v, F (-v + u) := by
      exact lintegral_congr fun v => by rw [sub_eq_add_neg, add_comm]
    _ = ∫⁻ v, F (v + u) := lintegral_neg_eq_self (fun v => F (v + u))
    _ = _ := lintegral_add_right_eq_self F u

public theorem resolvent_two_differences {s : ℝ} (hs : 0 < s) {F : Plane → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ u, ∫⁻ v, ENNReal.ofReal (heatKernel s u) * ENNReal.ofReal (heatKernel s v) * F (u - v)) =
      ∫⁻ z, ENNReal.ofReal (heatKernel (2 * s) z) * F z := by
  let p : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (heatKernel s x)
  have hp := KPZ.measurable_ofReal_heatKernel s
  change (∫⁻ u, ∫⁻ v, p u * p v * F (u - v)) = _
  have hchange (u : Plane) : (∫⁻ v, p u * p v * F (u - v)) =
      ∫⁻ z, p u * p (u - z) * F z := by
    conv_rhs => rw [← resolvent_lintegral_sub_right _ u]
    simp only [sub_sub_cancel]
  have hm : Measurable (fun w : Plane × Plane => p w.1 * p (w.1 - w.2) * F w.2) :=
    ((hp.comp measurable_fst).mul (hp.comp (measurable_fst.sub measurable_snd))).mul
      (hF.comp measurable_snd)
  simp_rw [hchange]
  rw [lintegral_lintegral_swap (f := fun u z => p u * p (u - z) * F z) hm.aemeasurable]
  apply lintegral_congr
  intro z
  have hpz : Measurable (fun u => p u * p (u - z)) := hp.mul (hp.comp (measurable_id.sub_const z))
  rw [lintegral_mul_const _ hpz, ← resolvent_heatKernel_difference hs z]
  simp_rw [ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hs.le _)]
  rfl

private theorem resolvent_gaussian_three_exponents (u z a : Plane) :
    (‖u‖ ^ 2 + ‖u - z‖ ^ 2 + ‖u - a‖ ^ 2) =
      ‖z‖ ^ 2 / 2 + 2 * ‖a - (1 / 2 : ℝ) • z‖ ^ 2 / 3 +
        3 * ‖u - (1 / 3 : ℝ) • (z + a)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change ((u 0) ^ 2 + (u 1) ^ 2) + ((u 0 - z 0) ^ 2 + (u 1 - z 1) ^ 2) +
      ((u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2) =
    ((z 0) ^ 2 + (z 1) ^ 2) / 2 +
      2 * ((a 0 - (1 / 2 : ℝ) * z 0) ^ 2 + (a 1 - (1 / 2 : ℝ) * z 1) ^ 2) / 3 +
      3 * ((u 0 - (1 / 3 : ℝ) * (z 0 + a 0)) ^ 2 +
        (u 1 - (1 / 3 : ℝ) * (z 1 + a 1)) ^ 2)
  ring

private theorem resolvent_heatKernel_three_id {s : ℝ} (hs : 0 < s) (u z a : Plane) :
    heatKernel s u * heatKernel s (u - z) * heatKernel s (u - a) =
      heatKernel (2 * s) z * heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z) *
        heatKernel (s / 3) (u - (1 / 3 : ℝ) • (z + a)) := by
  have hn := resolvent_gaussian_three_exponents u z a
  let X := ‖u‖ ^ 2
  let Y := ‖u - z‖ ^ 2
  let Z := ‖u - a‖ ^ 2
  let U := ‖z‖ ^ 2
  let V := ‖a - (1 / 2 : ℝ) • z‖ ^ 2
  let W := ‖u - (1 / 3 : ℝ) • (z + a)‖ ^ 2
  change X + Y + Z = U / 2 + 2 * V / 3 + 3 * W at hn
  have he : -X / (2 * s) + -Y / (2 * s) + -Z / (2 * s) =
      -U / (2 * (2 * s)) + -V / (2 * (3 * s / 2)) + -W / (2 * (s / 3)) := by
    field_simp
    linarith only [hn]
  have hc : (2 * Real.pi * s)⁻¹ * (2 * Real.pi * s)⁻¹ * (2 * Real.pi * s)⁻¹ =
      (2 * Real.pi * (2 * s))⁻¹ * (2 * Real.pi * (3 * s / 2))⁻¹ *
        (2 * Real.pi * (s / 3))⁻¹ := by
    field_simp
  simp only [heatKernel]
  change (2 * Real.pi * s)⁻¹ * Real.exp (-X / (2 * s)) *
    ((2 * Real.pi * s)⁻¹ * Real.exp (-Y / (2 * s))) *
    ((2 * Real.pi * s)⁻¹ * Real.exp (-Z / (2 * s))) =
    (2 * Real.pi * (2 * s))⁻¹ * Real.exp (-U / (2 * (2 * s))) *
    ((2 * Real.pi * (3 * s / 2))⁻¹ * Real.exp (-V / (2 * (3 * s / 2)))) *
    ((2 * Real.pi * (s / 3))⁻¹ * Real.exp (-W / (2 * (s / 3))))
  calc
    _ = ((2 * Real.pi * s)⁻¹ * (2 * Real.pi * s)⁻¹ * (2 * Real.pi * s)⁻¹) *
        Real.exp (-X / (2 * s) + -Y / (2 * s) + -Z / (2 * s)) := by
      simp only [Real.exp_add]
      ac_rfl
    _ = _ := by
      rw [hc, he]
      simp only [Real.exp_add]
      ac_rfl

private theorem resolvent_heatKernel_three_integral {s : ℝ} (hs : 0 < s) (z a : Plane) :
    (∫⁻ u, ENNReal.ofReal (heatKernel s u) * ENNReal.ofReal (heatKernel s (u - z)) *
      ENNReal.ofReal (heatKernel s (u - a))) =
      ENNReal.ofReal (heatKernel (2 * s) z) *
        ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) := by
  let c := (1 / 3 : ℝ) • (z + a)
  have he (u : Plane) :
      ENNReal.ofReal (heatKernel s u) * ENNReal.ofReal (heatKernel s (u - z)) *
        ENNReal.ofReal (heatKernel s (u - a)) =
      ENNReal.ofReal (heatKernel (2 * s) z) *
        ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) *
        ENNReal.ofReal (heatKernel (s / 3) (u - c)) := by
    simp_rw [← ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hs.le _)]
    rw [← ENNReal.ofReal_mul (mul_nonneg (resolvent_heatKernel_nonneg hs.le _)
      (resolvent_heatKernel_nonneg hs.le _))]
    rw [resolvent_heatKernel_three_id hs]
    rw [ENNReal.ofReal_mul (mul_nonneg (resolvent_heatKernel_nonneg (by positivity) _)
      (resolvent_heatKernel_nonneg (by positivity) _)),
      ENNReal.ofReal_mul (resolvent_heatKernel_nonneg (by positivity) _)]
  simp_rw [he]
  have hm : Measurable (fun u => ENNReal.ofReal (heatKernel (s / 3) (u - c))) :=
    (KPZ.measurable_ofReal_heatKernel (s / 3)).comp (measurable_id.sub_const c)
  rw [lintegral_const_mul _ hm]
  change _ * (∫⁻ u, ENNReal.ofReal (heatKernel (s / 3) (u + -c))) = _
  rw [lintegral_add_right_eq_self (fun u => ENNReal.ofReal (heatKernel (s / 3) u)) (-c),
    resolvent_lintegral_heatKernel (by positivity : 0 < s / 3), mul_one]

public theorem resolvent_three_differences {s : ℝ} (hs : 0 < s)
    {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, ∫⁻ v, ∫⁻ w, ENNReal.ofReal (heatKernel s u) *
      ENNReal.ofReal (heatKernel s v) * ENNReal.ofReal (heatKernel s w) *
        F (u - v, u - w)) =
      ∫⁻ z, ∫⁻ a, ENNReal.ofReal (heatKernel (2 * s) z) *
        ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) * F (z, a) := by
  let p : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (heatKernel s x)
  let H : Plane × Plane × Plane → ℝ≥0∞ := fun x =>
    p x.1 * p (x.1 - x.2.1) * p (x.1 - x.2.2) * F x.2
  have hp : Measurable p := KPZ.measurable_ofReal_heatKernel s
  have hH : Measurable H := by unfold H; fun_prop
  change (∫⁻ u, ∫⁻ v, ∫⁻ w, p u * p v * p w * F (u - v, u - w)) = _
  have hchange (u : Plane) :
      (∫⁻ v, ∫⁻ w, p u * p v * p w * F (u - v, u - w)) = ∫⁻ z, ∫⁻ a, H (u, z, a) := by
    conv_rhs => rw [← resolvent_lintegral_sub_right _ u]
    apply lintegral_congr
    intro v
    conv_rhs => rw [← resolvent_lintegral_sub_right _ u]
    simp only [H, sub_sub_cancel]
  simp_rw [hchange]
  have hH₁ (u : Plane) : Measurable (fun z : Plane × Plane => H (u, z)) :=
    hH.comp (measurable_const.prodMk measurable_id)
  simp_rw [← lintegral_prod _ (hH₁ _).aemeasurable]
  rw [lintegral_lintegral_swap (f := fun u z => H (u, z)) hH.aemeasurable]
  rw [lintegral_prod _ hH.aemeasurable.lintegral_prod_left']
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro a
  change (∫⁻ u, p u * p (u - z) * p (u - a) * F (z, a)) = _
  have hm : Measurable (fun u => p u * p (u - z) * p (u - a)) := by fun_prop
  rw [lintegral_mul_const _ hm, ← resolvent_heatKernel_three_integral hs]

end KPZ

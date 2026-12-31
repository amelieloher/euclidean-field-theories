module

public import KPZ.Proofs.Sec08.MomentKernels.FreeHeat
import KPZ.Proofs.Foundations.FeynmanKac.Laws
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetry and composition of the free heat flow

The free part of the resolvent in Step 2 of the proof of Lemma 8.4 is a positive quadratic
form because each free heat kernel factors at half time.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem moments_freeHeatDensity_neg {n : ℕ} (s : ℝ) (x : Fin n → Plane) :
    moments_freeHeatDensity s (-x) = moments_freeHeatDensity s x := by
  simp only [moments_freeHeatDensity, heatKernel, Pi.neg_apply, norm_neg]

public theorem moments_freeHeatDensity_measurable_joint {n : ℕ} :
    Measurable (fun q : ℝ × (Fin n → Plane) => moments_freeHeatDensity q.1 q.2) := by
  unfold moments_freeHeatDensity
  refine Finset.measurable_prod _ fun i _ => ?_
  exact resolvent_measurable_heatKernel.comp (measurable_fst.prodMk
    ((measurable_pi_apply i).comp measurable_snd))

private theorem moments_freeHeatDensity_kernel_eq {n : ℕ} (s : ℝ) (hs : 0 < s)
    (x y : Fin n → Plane) :
    feynmanKacKernel (fun _ : Fin n → Plane => 0) 0 s x y =
      ENNReal.ofReal (moments_freeHeatDensity s (y - x)) := by
  simp only [feynmanKacKernel, Pi.zero_apply, smul_zero, sub_zero, intervalIntegral.integral_zero,
    Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
  rw [moments_freeHeatDensity, ENNReal.ofReal_prod_of_nonneg]
  · rfl
  · exact fun i _ => resolvent_heatKernel_nonneg hs.le _

private theorem moments_freeHeatDensity_semigroup_lintegral {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x y : Fin n → Plane) :
    ENNReal.ofReal (moments_freeHeatDensity (a + b) (y - x)) =
      ∫⁻ z, ENNReal.ofReal (moments_freeHeatDensity a (z - x)) *
        ENNReal.ofReal (moments_freeHeatDensity b (y - z)) := by
  have h := (Foundations.feynmanKacKernelLaws n (fun _ => 0) measurable_const 0 (by simp)
    0 a b ha hb x y).2
  simpa only [moments_freeHeatDensity_kernel_eq _ ha, moments_freeHeatDensity_kernel_eq _ hb,
    moments_freeHeatDensity_kernel_eq _ (add_pos ha hb)] using h

private theorem moments_freeHeatDensity_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : Fin n → Plane) :
    moments_freeHeatDensity s x ≤ ((2 * Real.pi * s)⁻¹) ^ n := by
  unfold moments_freeHeatDensity
  have he : (∏ _i : Fin n, ((2 * Real.pi * s)⁻¹)) = ((2 * Real.pi * s)⁻¹) ^ n := by simp
  rw [← he]
  refine Finset.prod_le_prod₀ (fun i _ => resolvent_heatKernel_nonneg hs.le _) fun i _ => ?_
  unfold heatKernel
  conv_rhs => rw [← mul_one ((2 * Real.pi * s)⁻¹)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by positivity)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private theorem moments_freeHeatDensity_semigroup {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x y : Fin n → Plane) :
    (∫ z, moments_freeHeatDensity a (z - x) * moments_freeHeatDensity b (y - z)) =
      moments_freeHeatDensity (a + b) (y - x) := by
  have hb' : Continuous (fun z => moments_freeHeatDensity b (y - z)) :=
    (moments_heat_contDiff b).continuous.comp (continuous_const.sub continuous_id)
  have hi := (moments_freeHeatDensity_integrable ha x).mul_bdd
    (g := fun z => moments_freeHeatDensity b (y - z)) hb'.aestronglyMeasurable
    (c := ((2 * Real.pi * b)⁻¹) ^ n)
    (ae_of_all _ (fun z => by
      rw [Real.norm_of_nonneg (moments_freeHeatDensity_nonneg hb _)]
      exact moments_freeHeatDensity_le hb _))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun z => mul_nonneg
      (moments_freeHeatDensity_nonneg ha (z - x)) (moments_freeHeatDensity_nonneg hb (y - z))))
    hi.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_mul (moments_freeHeatDensity_nonneg ha _)]
  rw [← moments_freeHeatDensity_semigroup_lintegral ha hb,
    ENNReal.toReal_ofReal (moments_freeHeatDensity_nonneg (add_pos ha hb) _)]

public theorem moments_freeHeatFlow_measurable_joint {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × (Fin n → Plane) => moments_freeHeatFlow f p.1 p.2) := by
  have harg : Measurable (fun q : (ℝ × (Fin n → Plane)) × (Fin n → Plane) =>
      (q.1.1, q.2 - q.1.2)) :=
    measurable_fst.fst.prodMk (measurable_snd.sub measurable_fst.snd)
  have hp := moments_freeHeatDensity_measurable_joint.comp harg
  exact ((hp.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

private theorem moments_freeHeat_weighted_integrable {n : ℕ} {s : ℝ} (hs : 0 < s)
    {f g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      f p.1 * (moments_freeHeatDensity s (p.2 - p.1) * g p.2)) (volume.prod volume) := by
  let k (p : (Fin n → Plane) × (Fin n → Plane)) :=
    f p.1 * (moments_freeHeatDensity s (p.2 - p.1) * g p.2)
  have hp : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      moments_freeHeatDensity s (p.2 - p.1)) :=
    ((moments_heat_contDiff s).continuous.comp (continuous_snd.sub continuous_fst)).measurable
  have hm : AEStronglyMeasurable k (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_fst.mul (hp.mul (hg.comp measurable_snd)).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨ae_of_all _ fun x => ?_, ?_⟩
  · change Integrable (fun y => f x * (moments_freeHeatDensity s (y - x) * g y))
    exact ((moments_freeHeatDensity_integrable hs x).mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ hC)).const_mul (f x)
  · apply (hf.norm.mul_const C).mono' (hm.norm.integral_prod_right')
    apply ae_of_all
    intro x
    have hI := ((moments_freeHeatDensity_integrable hs x).mul_const C).const_mul ‖f x‖
    have hle (y : Fin n → Plane) :
        ‖k (x, y)‖ ≤ ‖f x‖ * (moments_freeHeatDensity s (y - x) * C) := by
      change ‖f x * (moments_freeHeatDensity s (y - x) * g y)‖ ≤ _
      simp only [norm_mul, Real.norm_of_nonneg (moments_freeHeatDensity_nonneg hs _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _)
        (moments_freeHeatDensity_nonneg hs _)) (norm_nonneg _)
    have hk := ((moments_freeHeatDensity_integrable hs x).mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ hC)).const_mul (f x)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine (integral_mono hk.norm hI hle).trans_eq ?_
    have hmass : (∫ y, moments_freeHeatDensity s (y - x)) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y =>
          moments_freeHeatDensity_nonneg hs (y - x)))
        (moments_freeHeatDensity_integrable hs x).aestronglyMeasurable,
        moments_freeHeatDensity_lintegral hs, ENNReal.toReal_one]
    rw [integral_const_mul, integral_mul_const, hmass, one_mul]

private theorem moments_freeHeatFlow_semigroup {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : (Fin n → Plane) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (x : Fin n → Plane) :
    moments_freeHeatFlow (fun z => moments_freeHeatFlow g b z) a x =
      moments_freeHeatFlow g (a + b) x := by
  have hI := moments_freeHeat_weighted_integrable hb
    (moments_freeHeatDensity_integrable ha x) hg hC
  change (∫ z, moments_freeHeatDensity a (z - x) *
    (∫ y, moments_freeHeatDensity b (y - z) * g y)) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hI]
  unfold moments_freeHeatFlow
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp_rw [← mul_assoc, integral_mul_const, moments_freeHeatDensity_semigroup ha hb]

public theorem moments_freeHeatFlow_symmetric {n : ℕ} {s : ℝ} (hs : 0 < s)
    {f g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    (∫ x, f x * moments_freeHeatFlow g s x) =
      ∫ x, moments_freeHeatFlow f s x * g x := by
  have hI := moments_freeHeat_weighted_integrable hs hf hg hC
  change (∫ x, f x * (∫ y, moments_freeHeatDensity s (y - x) * g y)) =
    ∫ y, (∫ x, moments_freeHeatDensity s (x - y) * f x) * g y
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp_rw [← mul_assoc, integral_mul_const]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change f x * moments_freeHeatDensity s (y - x) = moments_freeHeatDensity s (x - y) * f x
  rw [mul_comm (f x), ← neg_sub, moments_freeHeatDensity_neg]

public theorem moments_freeHeatFlow_positive_form {n : ℕ} {s : ℝ} (hs : 0 < s)
    {f : (Fin n → Plane) → ℝ} (hf : Integrable f) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    0 ≤ ∫ x, f x * moments_freeHeatFlow f s x := by
  have h₁ : s / 2 + s / 2 = s := by ring
  have h₂ : 0 < s / 2 := by positivity
  have harg : Measurable (fun x : Fin n → Plane => (s / 2, x)) :=
    measurable_const.prodMk measurable_id
  have hmeas := (moments_freeHeatFlow_measurable_joint hfm).fun_comp harg
  have he (x : Fin n → Plane) : moments_freeHeatFlow f s x =
      moments_freeHeatFlow (fun z => moments_freeHeatFlow f (s / 2) z) (s / 2) x := by
    rw [moments_freeHeatFlow_semigroup h₂ h₂ hfm hC, h₁]
  simp_rw [he]
  rw [moments_freeHeatFlow_symmetric h₂ hf hmeas (moments_freeHeatFlow_bound hC h₂)]
  exact integral_nonneg fun x => mul_self_nonneg _

end KPZ

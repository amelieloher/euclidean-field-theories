module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import KPZ.Proofs.Common.GaussianKernels

/-!
# Planar heat averages and their semigroup law

Adapted from `heatKernel_complete_square`, `heatKernel_mul_sub`, `integral_heatKernel_sub`
and `integral_heatKernel_mul_sub` in https://github.com/scottnarmstrong/Critical2DKPZ.
The semigroup acts on bounded measurable data, as used for the noiseless height in Section 2.
-/

public noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace KPZ.Foundations.HeightHeat

/-- Completion of squares for two positive heat times. -/
private theorem heatKernel_complete_square {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    ‖y‖ ^ 2 / (2 * s) + ‖x - y‖ ^ 2 / (2 * t) =
      ‖x‖ ^ 2 / (2 * (s + t)) +
        ‖y - (s / (s + t)) • x‖ ^ 2 / (2 * (s * t / (s + t))) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm x y]
  field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']
  ring

/-- Product of two heat kernels as one heat kernel times a shifted normalized Gaussian. -/
private theorem heatKernel_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    heatKernel s y * heatKernel t (x - y) =
      heatKernel (s + t) x * heatKernel (s * t / (s + t))
        (y - (s / (s + t)) • x) := by
  have hc : (2 * Real.pi * s)⁻¹ * (2 * Real.pi * t)⁻¹ =
      (2 * Real.pi * (s + t))⁻¹ * (2 * Real.pi * (s * t / (s + t)))⁻¹ := by
    field_simp
  have he : -‖y‖ ^ 2 / (2 * s) + -‖x - y‖ ^ 2 / (2 * t) =
      -‖x‖ ^ 2 / (2 * (s + t)) +
        -‖y - (s / (s + t)) • x‖ ^ 2 / (2 * (s * t / (s + t))) := by
    simpa only [neg_div, ← neg_add] using congrArg Neg.neg (heatKernel_complete_square hs ht x y)
  simp only [heatKernel]
  calc
    _ = ((2 * Real.pi * s)⁻¹ * (2 * Real.pi * t)⁻¹) *
        Real.exp (-‖y‖ ^ 2 / (2 * s) + -‖x - y‖ ^ 2 / (2 * t)) := by
      rw [Real.exp_add]
      ring
    _ = ((2 * Real.pi * (s + t))⁻¹ * (2 * Real.pi * (s * t / (s + t)))⁻¹) *
        Real.exp (-‖x‖ ^ 2 / (2 * (s + t)) +
          -‖y - (s / (s + t)) • x‖ ^ 2 / (2 * (s * t / (s + t)))) := by rw [hc, he]
    _ = _ := by rw [Real.exp_add]; ring

/-- Translation does not change the mass of the heat kernel. -/
private theorem integral_heatKernel_sub {u : ℝ} (hu : 0 < u) (a : Plane) :
    ∫ y : Plane, heatKernel u (y - a) = 1 := by
  simpa only [sub_eq_add_neg] using
    (integral_add_right_eq_self (heatKernel u) (-a)).trans (KPZ.integral_heatKernel hu)

/-- Convolution of two positive-time planar heat kernels gives the heat kernel at the sum of the times. -/
private theorem integral_heatKernel_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Plane) :
    ∫ y : Plane, heatKernel s y * heatKernel t (x - y) = heatKernel (s + t) x := by
  simp_rw [heatKernel_mul_sub hs ht]
  rw [integral_const_mul, integral_heatKernel_sub (div_pos (mul_pos hs ht) (add_pos hs ht)),
    mul_one]

/-- Planar heat averaging of a real-valued function. -/
@[expose] def heatAverage (s : ℝ) (g : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, heatKernel s (x - y) * g y

theorem kernel_mass {s : ℝ} (hs : 0 < s) (x : Plane) :
    ∫ y, heatKernel s (x - y) = 1 := by
  simp_rw [show ∀ y : Plane, heatKernel s (x - y) = heatKernel s (y - x) from fun y => by
    simp only [heatKernel, ← neg_sub x y, norm_neg]]
  exact integral_heatKernel_sub hs x

theorem heatAverage_integrable {g : Plane → ℝ} (hm : Measurable g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) {s : ℝ} (hs : 0 < s) (x : Plane) :
    Integrable (fun y => heatKernel s (x - y) * g y) := by
  refine ((kernel_integrable hs x).mul_const B).mono' (Measurable.aestronglyMeasurable ?_)
    (ae_of_all _ fun y => ?_)
  · unfold heatKernel
    fun_prop
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (kernel_pos hs _).le]
    exact mul_le_mul_of_nonneg_left (hb y) (kernel_pos hs _).le

theorem measurable_heatAverage (s : ℝ) {g : Plane → ℝ} (hm : Measurable g) :
    Measurable (heatAverage s g) := by
  have hi : Measurable (fun p : Plane × Plane => heatKernel s (p.1 - p.2) * g p.2) := by
    unfold heatKernel
    fun_prop
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable

private theorem heatAverage_mono {g k : Plane → ℝ} {s : ℝ} (hs : 0 < s) (x : Plane)
    (hg : Integrable (fun y => heatKernel s (x - y) * g y))
    (hk : Integrable (fun y => heatKernel s (x - y) * k y)) (h : ∀ y, g y ≤ k y) :
    heatAverage s g x ≤ heatAverage s k x :=
  integral_mono hg hk fun y => mul_le_mul_of_nonneg_left (h y) (kernel_pos hs _).le

private theorem heatAverage_const {s : ℝ} (hs : 0 < s) (B : ℝ) (x : Plane) :
    heatAverage s (fun _ => B) x = B := by
  rw [heatAverage, integral_mul_const, kernel_mass hs x, one_mul]

theorem heatAverage_bounds {g : Plane → ℝ} {A B s : ℝ} (hs : 0 < s)
    (hm : Measurable g) (ha : ∀ y, A ≤ g y) (hb : ∀ y, g y ≤ B) (x : Plane) :
    A ≤ heatAverage s g x ∧ heatAverage s g x ≤ B := by
  have hi := heatAverage_integrable hm
    (B := max (-A) B) (fun y => abs_le.mpr ⟨by linarith [le_max_left (-A) B, ha y],
      (hb y).trans (le_max_right _ _)⟩) hs x
  constructor
  · rw [← heatAverage_const hs A x]
    exact heatAverage_mono hs x ((kernel_integrable hs x).mul_const A) hi ha
  · rw [← heatAverage_const hs B x]
    exact heatAverage_mono hs x hi ((kernel_integrable hs x).mul_const B) hb

theorem heatAverage_periodic (s : ℝ) {l : ℝ≥0∞} {g : Plane → ℝ} (hg : IsPeriodic l g) :
    IsPeriodic l (heatAverage s g) := by
  intro a ha x
  unfold heatAverage
  rw [← integral_add_right_eq_self (fun y => heatKernel s (x + a - y) * g y) a]
  simp only [add_sub_add_right_eq_sub, hg a ha]

private theorem integral_kernel_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : Plane) :
    ∫ y, heatKernel s (x - y) * heatKernel t (y - z) = heatKernel (s + t) (x - z) := by
  rw [← integral_add_right_eq_self (fun y => heatKernel s (x - y) * heatKernel t (y - z)) z]
  simp only [add_sub_cancel_right]
  convert integral_heatKernel_mul_sub ht hs (x - z) using 1
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only; rw [sub_add_eq_sub_sub_swap, mul_comm]
  · rw [add_comm]

theorem heatAverage_comp {g : Plane → ℝ} (hm : Measurable g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Plane) :
    heatAverage s (heatAverage t g) x = heatAverage (s + t) g x := by
  let k (y z : Plane) := heatKernel s (x - y) * heatKernel t (y - z)
  have hk : Measurable (Function.uncurry k) := by unfold k Function.uncurry heatKernel; fun_prop
  have hi : Integrable (Function.uncurry k) (volume.prod volume) := by
    refine (integrable_prod_iff hk.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_, ?_⟩
    · change Integrable (fun z => heatKernel s (x - y) * heatKernel t (y - z))
      exact (kernel_integrable ht y).const_mul _
    · simp_rw [Function.uncurry, k, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (kernel_pos hs _).le, abs_of_nonneg (kernel_pos ht _).le,
      integral_const_mul, kernel_mass ht, mul_one]
      exact kernel_integrable hs x
  have hkg : Integrable (fun p : Plane × Plane => k p.1 p.2 * g p.2)
      (volume.prod volume) := by
    refine (hi.mul_const B).mono' (hk.mul (hm.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖k p.1 p.2 * g p.2‖ ≤ k p.1 p.2 * B
    have hpos : 0 ≤ k p.1 p.2 := mul_nonneg (kernel_pos hs _).le (kernel_pos ht _).le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hb _) hpos
  unfold heatAverage
  simp_rw [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap hkg]
  simp_rw [integral_mul_const, integral_kernel_product hs ht]

end KPZ.Foundations.HeightHeat

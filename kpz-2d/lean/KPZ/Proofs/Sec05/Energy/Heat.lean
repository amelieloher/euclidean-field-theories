module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction

/-!
# Changing the smoothing time of a maximiser

The heat-semigroup mixture and the reciprocal Gaussian factor are used in
Step 1 of the proof of Proposition 5.10.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

open Foundations.HeightHeat

/-- The probability density of the mixing centre for the transition from time one to time `s`. -/
@[expose] public noncomputable def centreDensity (s : ℝ) (h : Height) (x : Plane) : ℝ :=
  heatKernel (s - 1) (0 - x) *
    heatAverage 1 (fun y => Real.exp (h y)) x /
      heatAverage s (fun y => Real.exp (h y)) 0

public theorem mix_maximiser_integral {s : ℝ} (hs : 1 < s) {h : Height} {B : ℝ}
    (hB : ∀ y, h y ≤ B) {f : Plane → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) :
    (∫ y, f y ∂maximiser s h 0) =
      ∫ x, centreDensity s h x * (∫ y, f y ∂maximiser 1 h x) := by
  let g (y : Plane) := Real.exp (h y)
  let Z (t : ℝ) (x : Plane) := heatAverage t g x
  have hm : Measurable g := h.continuous.measurable.exp
  have hp (t : ℝ) (ht : 0 < t) (x : Plane) : 0 < Z t x :=
    average_pos ht h.continuous.measurable hB x
  have hs₀ : 0 < s := zero_lt_one.trans hs
  have hb (y : Plane) : |f y * g y| ≤ C * Real.exp B := by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hC y) (Real.exp_le_exp.mpr (hB y)) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hC y))
  have hsemi := heatAverage_comp (hf.mul hm) hb (sub_pos.mpr hs) one_pos (0 : Plane)
  rw [sub_add_cancel] at hsemi
  rw [maximiser_integral_eq hs₀ h.continuous.measurable 0 (hp s hs₀ 0)]
  change heatAverage s (f * g) 0 / Z s 0 = _
  rw [← hsemi]
  change ((∫ x, heatKernel (s - 1) (0 - x) * heatAverage 1 (f * g) x) / Z s 0) = _
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [maximiser_integral_eq one_pos h.continuous.measurable x (hp 1 one_pos x)]
    change heatKernel (s - 1) (0 - x) * heatAverage 1 (fun y => f y * g y) x / Z s 0 =
      heatKernel (s - 1) (0 - x) * Z 1 x / Z s 0 *
        (heatAverage 1 (fun y => f y * g y) x / Z 1 x)
    field_simp [(hp 1 one_pos x).ne']

public theorem centreDensity_nonneg {s : ℝ} (hs : 1 < s) {h : Height} {B : ℝ}
    (hB : ∀ y, h y ≤ B) (x : Plane) : 0 ≤ centreDensity s h x := by
  have ha (t : ℝ) (ht : 0 < t) (z : Plane) :
      0 < heatAverage t (fun y => Real.exp (h y)) z :=
    average_pos ht h.continuous.measurable hB z
  exact div_nonneg (mul_nonneg (kernel_pos (sub_pos.mpr hs) _).le (ha 1 one_pos x).le)
    (ha s (zero_lt_one.trans hs) 0).le

public theorem centreDensity_integrable {s : ℝ} (hs : 1 < s) {h : Height} {B : ℝ}
    (hB : ∀ y, h y ≤ B) : Integrable (centreDensity s h) := by
  let g (y : Plane) := Real.exp (h y)
  have hm : Measurable g := h.continuous.measurable.exp
  have hb (y : Plane) : g y ≤ Real.exp B := Real.exp_le_exp.mpr (hB y)
  have h1 (x : Plane) : |heatAverage 1 g x| ≤ Real.exp B := by
    obtain ⟨hl, hu⟩ := heatAverage_bounds one_pos hm (fun y => (Real.exp_pos (h y)).le) hb x
    rwa [abs_of_nonneg hl]
  exact ((heatAverage_integrable (measurable_heatAverage 1 hm) h1 (sub_pos.mpr hs) 0).div_const
    (heatAverage s g 0)).congr (ae_of_all _ fun _ => rfl)

public theorem centreDensity_mass {s : ℝ} (hs : 1 < s) {h : Height} {B : ℝ}
    (hB : ∀ y, h y ≤ B) : ∫ x, centreDensity s h x = 1 := by
  have hp (t : ℝ) (ht : 0 < t) (x : Plane) :=
    maximiser_probability ht h.continuous.measurable hB x
  have eq (t : ℝ) (ht : 0 < t) (x : Plane) :
      (∫ _ : Plane, (1 : ℝ) ∂maximiser t h x) = 1 := by
    let := hp t ht x
    simp
  simpa only [eq 1 one_pos, eq s (zero_lt_one.trans hs), mul_one] using
    (mix_maximiser_integral hs hB (f := fun _ => 1) measurable_const
      (C := 1) (fun _ => by rw [abs_one])).symm

/-- Compare all heat averages after time one on the unit torus using the Gaussian
row comparison at times one half and one. -/
public theorem unit_heat_compare {g : Plane → ℝ} (hm : Measurable g) (hp : IsPeriodic 1 g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) (hn : ∀ y, 0 ≤ g y)
    {s : ℝ} (hs : 1 ≤ s) (x y : Plane) :
    heatAverage s g x ≤ heatRowConstant 1 * heatAverage 1 g y := by
  have hl : 0 < (1 : ℝ≥0∞).toReal := by simp
  have h := fun z => heatAverage_compare_times hl hm hp hb hn (a := 1 / 2) (by norm_num) z y
  simp only [show 2 * (1 / 2 : ℝ) = 1 by norm_num] at h
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hs' : 0 < s - 1 / 2 := by linarith
  rw [← show s - 1 / 2 + 1 / 2 = s by ring, ← heatAverage_comp hm hb hs' hhalf]
  exact (heatAverage_bounds hs' (measurable_heatAverage _ hm)
    (fun z => (heatAverage_bounds hhalf hm hn (fun i => (le_abs_self _).trans (hb i)) z).1)
    h x).2

public theorem unit_heat_compare_reverse {g : Plane → ℝ} (hm : Measurable g)
    (hp : IsPeriodic 1 g) {B : ℝ} (hb : ∀ y, |g y| ≤ B) (hn : ∀ y, 0 ≤ g y)
    {s : ℝ} (hs : 1 ≤ s) (x y : Plane) :
    heatAverage 1 g x ≤ heatRowConstant 1 * heatAverage s g y := by
  rcases hs.eq_or_lt with rfl | hs
  · exact unit_heat_compare hm hp hb hn le_rfl x y
  let C := heatRowConstant 1
  have hc : 0 < C := zero_lt_one.trans (heatRowConstant_gt_one 1)
  have hlo (z : Plane) : heatAverage 1 g x / C ≤ heatAverage 1 g z :=
    (div_le_iff₀ hc).mpr ((unit_heat_compare hm hp hb hn le_rfl x z).trans_eq (mul_comm _ _))
  have hhi (z : Plane) : heatAverage 1 g z ≤ B :=
    (heatAverage_bounds one_pos hm hn (fun i => (le_abs_self _).trans (hb i)) z).2
  have h := (heatAverage_bounds (sub_pos.mpr hs) (measurable_heatAverage 1 hm) hlo hhi y).1
  rw [heatAverage_comp hm hb (sub_pos.mpr hs) one_pos, sub_add_cancel] at h
  exact ((div_le_iff₀ hc).mp h).trans_eq (mul_comm _ _)

/-- Completion of the square in the density ratio in Step 1 of the proof of Proposition 5.10. -/
public theorem centre_gaussian_ratio {s : ℝ} (hs : 1 < s) (x z : Plane) :
    heatKernel (s - 1) x * heatKernel 1 z / heatKernel s (x + z) =
      s ^ 2 * heatKernel (s * (s - 1)) (x - (s - 1) • z) := by
  have ht := sub_pos.mpr hs
  have hs₀ := zero_lt_one.trans hs
  have hsq :
      -‖x‖ ^ 2 / (2 * (s - 1)) + -‖z‖ ^ 2 / (2 * 1) -
        (-‖x + z‖ ^ 2 / (2 * s)) =
      -‖x - (s - 1) • z‖ ^ 2 / (2 * (s * (s - 1))) := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    field_simp [hs₀.ne', ht.ne']
    ring
  simp only [heatKernel]
  rw [mul_mul_mul_comm, mul_div_mul_comm, ← Real.exp_add, ← Real.exp_sub, hsq]
  field_simp [Real.pi_ne_zero, hs₀.ne', ht.ne']

public theorem centreDensity_le {s : ℝ} (hs : 1 < s) {h : Height} {B : ℝ}
    (hB : ∀ y, h y ≤ B) (x : Plane) :
    centreDensity s h x ≤
      s ^ 2 * (∫ y, heatKernel (s * (s - 1)) (x - (s - 1) • (y - x)) ∂maximiser 1 h x) := by
  let Z (t : ℝ) (x : Plane) := heatAverage t (fun y => Real.exp (h y)) x
  let u := s - 1
  let a := heatKernel u x
  let c := Z 1 x / Z s 0
  let W (y : Plane) := heatKernel (s * u) (x - u • (y - x))
  have hs₀ := zero_lt_one.trans hs
  have hu : 0 < u := sub_pos.mpr hs
  have ha : 0 < a := kernel_pos hu _
  have hZ1 : 0 < Z 1 x := average_pos one_pos h.continuous.measurable hB _
  have hZs : 0 < Z s 0 := average_pos hs₀ h.continuous.measurable hB _
  have hWm : Measurable W := by unfold W heatKernel; fun_prop
  have hW (y : Plane) : |W y| ≤ (2 * Real.pi * (s * u))⁻¹ := by
    have hu' : 0 < s * u := mul_pos hs₀ hu
    unfold W heatKernel
    rw [abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  let p (y : Plane) := heatKernel 1 (x - y) * Real.exp (h y)
  let q (y : Plane) := heatKernel s (0 - y) * Real.exp (h y)
  have hp := average_integrable one_pos h.continuous.measurable hB x
  have hq := average_integrable hs₀ h.continuous.measurable hB (0 : Plane)
  have hpm : Measurable p := by unfold p heatKernel; fun_prop
  have hw : Integrable (fun y => W y * p y) :=
    (hp.norm.mul_const _).mono' (hWm.mul hpm).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_eq_abs (W y), mul_comm ‖p y‖]
        exact mul_le_mul_of_nonneg_right (hW y) (norm_nonneg _))
  have hratio (y : Plane) : a * heatKernel 1 (x - y) =
      s ^ 2 * W y * heatKernel s (0 - y) := by
    have H := centre_gaussian_ratio hs x (y - x)
    have he (t : ℝ) (z : Plane) : heatKernel t (-z) = heatKernel t z := by
      simp only [heatKernel, norm_neg]
    rw [add_sub_cancel] at H
    rw [← neg_sub y x, he 1, zero_sub, he s]
    exact (div_eq_iff (kernel_pos hs₀ _).ne').mp H
  have hm := integral_mono (hp.const_mul (2 * c * a))
    ((hq.const_mul (c ^ 2 * a)).add (hw.const_mul (s ^ 2))) (fun y => by
      change 2 * c * a * p y ≤ c ^ 2 * a * q y + s ^ 2 * (W y * p y)
      have hY := mul_nonneg (sq_nonneg (c * heatKernel s (0 - y) - heatKernel 1 (x - y)))
        (mul_nonneg ha.le (Real.exp_pos (h y)).le)
      have hqp : 0 < heatKernel s (0 - y) := kernel_pos hs₀ _
      apply le_of_mul_le_mul_right ?_ hqp
      have heq : s ^ 2 * (W y * p y) * heatKernel s (0 - y) =
          a * heatKernel 1 (x - y) ^ 2 * Real.exp (h y) := calc
        _ = (s ^ 2 * W y * heatKernel s (0 - y)) * p y := by ring
        _ = _ := by rw [← hratio]; dsimp [p]; ring
      rw [add_mul, heq]
      dsimp only [p, q]
      linear_combination hY)
  simp only [Pi.add_apply, integral_add (hq.const_mul _) (hw.const_mul _), integral_const_mul] at hm
  change 2 * c * a * Z 1 x ≤ c ^ 2 * a * Z s 0 + s ^ 2 * ∫ y, W y * p y at hm
  have hout : c ^ 2 * a * Z s 0 = c * a * Z 1 x := by
    dsimp only [c]
    field_simp
  rw [hout] at hm
  change heatKernel u (0 - x) * Z 1 x / Z s 0 ≤ _
  rw [maximiser_integral_eq one_pos h.continuous.measurable x hZ1]
  have hwint : heatAverage 1 (fun y => W y * Real.exp (h y)) x = ∫ y, W y * p y := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp [p]; ring
  rw [hwint, zero_sub, show heatKernel u (-x) = a by simp [a, heatKernel]]
  have he : a * Z 1 x / Z s 0 * Z 1 x = c * a * Z 1 x := by dsimp [c]; ring
  rw [show s ^ 2 * ((∫ y, W y * p y) / Z 1 x) = (s ^ 2 * ∫ y, W y * p y) / Z 1 x by ring]
  -- Cancel the first-moment term from the integrated square.
  apply (le_div_iff₀ hZ1).2
  rw [he]
  linarith only [hm]

end KPZ.Energy

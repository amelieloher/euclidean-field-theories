module

public import SigmaModel.Statements.Bg.Lattice.PlaneHeat
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The scaled Gaussian for `PlaneHeatDerivatives`

L496–L504 specify the planar heat flow. L8186 uses its eighth moment.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg.HeatDerivatives

@[expose] noncomputable def density (z : Amb 2) : ℝ := planeHeatKernel 1 z

theorem density_nonneg (z : Amb 2) : 0 ≤ density z := by
  unfold density planeHeatKernel
  positivity

theorem continuous_density : Continuous density := by
  unfold density planeHeatKernel
  fun_prop

theorem integral_density : ∫ z, density z = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Amb 2)
    (b := (4 : ℝ)⁻¹) (by positivity)
  have hd : Module.finrank ℝ (Amb 2) = 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [hd] at h
  norm_num at h
  have he (z : Amb 2) : density z = (4 * Real.pi)⁻¹ *
      Real.exp (-((1 : ℝ) / 4 * ‖z‖ ^ 2)) := by
    unfold density planeHeatKernel
    simp only [mul_one]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, h]
  field_simp [Real.pi_ne_zero]

private theorem integrable_radialGaussian (b : ℝ) (hb : 0 < b) :
    Integrable (fun z : Amb 2 => Real.exp (-b * ‖z‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : Amb 2)).norm
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re] using h

private theorem weight_le_exponential (r : ℝ) :
    (1 + r) ^ 8 ≤ (16 : ℝ) ^ 4 * 24 * Real.exp (1 + r ^ 2 / 8) := by
  have hsq : (1 + r) ^ 2 ≤ 16 * (1 + r ^ 2 / 8) := by
    nlinarith [sq_nonneg (r - 1)]
  have hp := Real.pow_div_factorial_le_exp (1 + r ^ 2 / 8) (by positivity) 4
  norm_num [Nat.factorial] at hp
  have he : (1 + r ^ 2 / 8) ^ 4 ≤ 24 * Real.exp (1 + r ^ 2 / 8) := by linarith
  calc
    (1 + r) ^ 8 = ((1 + r) ^ 2) ^ 4 := by ring
    _ ≤ (16 * (1 + r ^ 2 / 8)) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) hsq _
    _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr

theorem integrable_density_weight :
    Integrable (fun z : Amb 2 => density z * (1 + ‖z‖) ^ 8) := by
  let A : ℝ := (4 * Real.pi)⁻¹ * ((16 : ℝ) ^ 4 * 24) * Real.exp 1
  refine ((integrable_radialGaussian (1 / 8) (by norm_num)).const_mul A).mono'
    ((continuous_density.mul ((continuous_const.add continuous_norm).pow 8)).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg z) (by positivity))]
  calc
    density z * (1 + ‖z‖) ^ 8 ≤
        density z * ((16 : ℝ) ^ 4 * 24 * Real.exp (1 + ‖z‖ ^ 2 / 8)) :=
      mul_le_mul_of_nonneg_left (weight_le_exponential _) (density_nonneg z)
    _ = _ := by
      simp only [A, density, planeHeatKernel, mul_one, Real.exp_add]
      rw [show -(‖z‖ ^ 2) / 4 = -(1 / 8 : ℝ) * ‖z‖ ^ 2 - ‖z‖ ^ 2 / 8 by ring,
        Real.exp_sub]
      field_simp [ne_of_gt (Real.exp_pos (‖z‖ ^ 2 / 8))]

theorem integrable_density : Integrable density := by
  refine integrable_density_weight.mono' continuous_density.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (density_nonneg z)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (one_le_pow₀ (by linarith [norm_nonneg z] : 1 ≤ 1 + ‖z‖) (n := 8)) (density_nonneg z)

theorem integrable_density_norm : Integrable (fun z : Amb 2 => density z * ‖z‖) := by
  refine integrable_density_weight.mono'
    (continuous_density.mul continuous_norm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg z) (norm_nonneg z))]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg z)
  calc
    ‖z‖ ≤ 1 + ‖z‖ := by linarith
    _ ≤ (1 + ‖z‖) ^ 8 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith [norm_nonneg z] : 1 ≤ 1 + ‖z‖) (by decide : 1 ≤ (8 : ℕ))

theorem integrable_density_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Amb 2 → F} (hg : Continuous g) {B : ℝ} (hB : ∀ z, ‖g z‖ ≤ B) :
    Integrable (fun z => density z • g z) := by
  refine (integrable_density.mul_const B).mono' (continuous_density.smul hg).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_of_nonneg (density_nonneg z)]
  exact mul_le_mul_of_nonneg_left (hB z) (density_nonneg z)

theorem planeHeat_eq_scaled (f : Amb 2 → ℝ) (x : Amb 2) {t : ℝ} (ht : 0 ≤ t) :
    planeHeat t f x = ∫ z : Amb 2, density z * f (x + Real.sqrt t • z) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [planeHeat, integral_mul_const, integral_density]
  rw [planeHeat, ite_eq_left ht]
  let g : Amb 2 → ℝ := fun z =>
    (4 * Real.pi * t)⁻¹ * Real.exp (-‖z‖ ^ 2 / (4 * t)) * f (x + z)
  have hshift : (∫ y, (4 * Real.pi * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y) =
      ∫ y, g y := by
    rw [← integral_add_left_eq_self _ (μ := volume) x]
    apply integral_congr_ae
    filter_upwards with y
    simp [g, sub_add_cancel_left, norm_neg]
  rw [hshift]
  have hscale := Measure.integral_comp_smul_of_nonneg volume g (Real.sqrt t)
    (hR := Real.sqrt_nonneg _)
  rw [show Module.finrank ℝ (Amb 2) = 2 by
    rw [finrank_euclideanSpace, Fintype.card_fin], Real.sq_sqrt ht.le, smul_eq_mul] at hscale
  have hpoint (z : Amb 2) : g (Real.sqrt t • z) =
      t⁻¹ * (density z * f (x + Real.sqrt t • z)) := by
    have hexp : -‖Real.sqrt t • z‖ ^ 2 / (4 * t) = -‖z‖ ^ 2 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt ht.le]
      field_simp [ht.ne']
    simp only [g, hexp, density, planeHeatKernel, mul_one, mul_inv_rev]
    ring
  simp_rw [hpoint] at hscale
  rw [integral_const_mul] at hscale
  exact mul_left_cancel₀ (inv_ne_zero ht.ne') hscale.symm

end SigmaModel.Bg.HeatDerivatives

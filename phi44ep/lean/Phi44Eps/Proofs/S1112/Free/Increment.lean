module

public import Phi44Eps.Defs.S1112.ContinuumKernels
import Phi44Eps.Proofs.S1112.Free.Fourier
import Phi44Eps.Proofs.S1112.Free.Heat
import Phi44Eps.Proofs.S1112.Free.Symbol
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The function `J_r = 𝒢_r * Q_r * 𝒢_r`

It is positive and continuous, and it is the inverse Fourier transform of `Q̂_r 𝒢̂_r²` (`paper/phi44eps.tex`, e.ampl.freeflow, line 4312).
-/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.FreeField

theorem cutDensity_eq (ε : ℝ) {r : ℝ} (hr : 0 < r) (x : Space) :
    cutDensity ε r x = (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, cutDensityFourier ε r q * Real.cos ⟪q, x⟫ := by
  have h : spaceHeatKernel r x = heat (r ^ 2) x := rfl
  simp_rw [cutDensity, cutDensityFourier, h, heat_eq (by positivity : 0 < r ^ 2), mul_assoc (alphaExp ε * cutMass ε r)]
  rw [integral_const_mul]
  ring

theorem freeCutDensity_neg (ε r : ℝ) (x : Space) : freeCutDensity ε r (-x) = freeCutDensity ε r x := by
  simp only [freeCutDensity, inner_neg_right, Real.cos_neg]

/-- An inverse Fourier transform is continuous. -/
private theorem continuous_inverse {m : Space → ℝ} (hm : Integrable m) : Continuous fun x : Space => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, m q * Real.cos ⟪q, x⟫ := by
  refine continuous_const.mul (continuous_of_dominated (bound := fun q => ‖m q‖) (fun x => ?_) (fun x => .of_forall fun q => ?_) hm.norm
    (.of_forall fun q => by fun_prop))
  · exact hm.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
include hε hε1

private theorem integral_sin_freeCutCov {r : ℝ} (hr : 0 < r) (q : Space) : ∫ x, Real.sin ⟪q, x⟫ ∂freeCutCov ε r = 0 := by
  rw [integral_freeCutCov hε hε1 hr]
  have h := integral_neg_eq_self (fun x : Space => freeCutDensity ε r x * Real.sin ⟪q, x⟫) volume
  simp only [freeCutDensity_neg, inner_neg_right, Real.sin_neg, mul_neg, integral_neg] at h
  linarith

/-- Convolution with `𝒢_r` multiplies the transform by `𝒢̂_r`. -/
private theorem integral_inverse {r : ℝ} (hr : 0 < r) {m : Space → ℝ} (hm : Integrable m) (x : Space) :
    ∫ z, ((2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, m q * Real.cos ⟪q, x - z⟫) ∂freeCutCov ε r =
      (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, m q * freeCutFourier ε r q * Real.cos ⟪q, x⟫ := by
  have hfin := isFiniteMeasure_freeCutCov hε hε1 hr
  have hj : Integrable (fun p : Space × Space => m p.2 * Real.cos ⟪p.2, x - p.1⟫) ((freeCutCov ε r).prod volume) :=
    (hm.comp_snd (freeCutCov ε r)).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  rw [integral_const_mul, integral_integral_swap hj]
  congr 2
  funext q
  have hc : Integrable (fun z => Real.cos ⟪q, z⟫) (freeCutCov ε r) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have hs : Integrable (fun z => Real.sin ⟪q, z⟫) (freeCutCov ε r) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun _ => Real.abs_sin_le_one _)
  have h1 : ∫ z, Real.cos ⟪q, z⟫ ∂freeCutCov ε r = freeCutFourier ε r q := measureFourier_freeCutCov hε hε1 hr q
  simp_rw [inner_sub_right, Real.cos_sub]
  rw [integral_const_mul, integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul, h1, integral_sin_freeCutCov hε hε1 hr]
  ring

theorem aestronglyMeasurable_freeCutFourier {r : ℝ} (hr : 0 < r) : AEStronglyMeasurable (freeCutFourier ε r) volume := by
  have h1 : AEStronglyMeasurable (fun q : Space => Real.exp (1 * ‖q‖ ^ 2)) volume := Continuous.aestronglyMeasurable (by fun_prop)
  refine (h1.mul (integrable_gauss_freeCutFourier hε hε1 hr one_pos).aestronglyMeasurable).congr (.of_forall fun q => ?_)
  change Real.exp (1 * ‖q‖ ^ 2) * (Real.exp (-(1 * ‖q‖ ^ 2)) * freeCutFourier ε r q) = freeCutFourier ε r q
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

omit hε hε1 in
private theorem integrable_cutDensityFourier (ε : ℝ) {r : ℝ} (hr : 0 < r) : Integrable (cutDensityFourier ε r) :=
  (integrable_gauss (b := r ^ 2) (by positivity)).const_mul (alphaExp ε * cutMass ε r)

private theorem integrable_mul_freeCutFourier {r : ℝ} (hr : 0 < r) {m : Space → ℝ} (hm : Integrable m) : Integrable fun q => m q * freeCutFourier ε r q :=
  hm.mul_bdd (c := (cutMass ε r)⁻¹) (aestronglyMeasurable_freeCutFourier hε hε1 hr) (.of_forall fun q => by
    rw [Real.norm_of_nonneg (freeCutFourier_pos hε hε1 hr q).le]
    exact freeCutFourier_le hε hε1 hr q)

private theorem integral_cutDensity {r : ℝ} (hr : 0 < r) (x : Space) : ∫ z, cutDensity ε r (x - z) ∂freeCutCov ε r =
    (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, cutDensityFourier ε r q * freeCutFourier ε r q * Real.cos ⟪q, x⟫ := by
  simp_rw [cutDensity_eq ε hr]
  exact integral_inverse hε hε1 hr (integrable_cutDensityFourier ε hr) x

/-- The Fourier formula for `J_r`. -/
theorem freeCutIncrement_eq {r : ℝ} (hr : 0 < r) (x : Space) : freeCutIncrement ε r x =
    (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, cutDensityFourier ε r q * freeCutFourier ε r q ^ 2 * Real.cos ⟪q, x⟫ := by
  rw [freeCutIncrement]
  simp_rw [integral_cutDensity hε hε1 hr]
  rw [integral_inverse hε hε1 hr (integrable_mul_freeCutFourier hε hε1 hr (integrable_cutDensityFourier ε hr))]
  congr 2
  funext q
  ring

theorem continuous_freeCutIncrement {r : ℝ} (hr : 0 < r) : Continuous (freeCutIncrement ε r) := by
  have h := integrable_mul_freeCutFourier hε hε1 hr (integrable_mul_freeCutFourier hε hε1 hr (integrable_cutDensityFourier ε hr))
  refine (continuous_inverse h).congr fun x => ?_
  rw [freeCutIncrement_eq hε hε1 hr]
  congr 2
  funext q
  ring

omit hε hε1 in
private theorem integral_pos_of_pos {μ : Measure Space} (hμ : μ ≠ 0) {f : Space → ℝ} (hf : ∀ x, 0 < f x) (hi : Integrable f μ) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi]
  have h : Function.support f = univ := eq_univ_of_forall fun x => (hf x).ne'
  rw [h]
  exact Measure.measure_univ_pos.2 hμ

theorem freeCutIncrement_pos {r : ℝ} (hr : 0 < r) (x : Space) : 0 < freeCutIncrement ε r x := by
  have hfin := isFiniteMeasure_freeCutCov hε hε1 hr
  have hμ : freeCutCov ε r ≠ 0 := by
    rw [← Measure.measure_univ_pos, freeCutCov_univ hε hε1 hr, ENNReal.ofReal_pos]
    exact inv_pos.2 (cutMass_pos hε1 hr)
  have hA : 0 < alphaExp ε * cutMass ε r := mul_pos (by linarith [half_alpha_ge hε]) (cutMass_pos hε1 hr)
  have hr2 : 0 < r ^ 2 := by positivity
  have hpos (y : Space) : 0 < cutDensity ε r y := mul_pos hA (heat_pos hr2 y)
  have hc : Continuous (cutDensity ε r) := continuous_const.mul (continuous_heat (r ^ 2))
  have hb (y : Space) : ‖cutDensity ε r y‖ ≤ alphaExp ε * cutMass ε r * (r ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.norm_of_nonneg (hpos y).le]
    exact mul_le_mul_of_nonneg_left (heat_le_rpow hr2 y) hA.le
  have hj : Integrable (fun p : Space × Space => cutDensity ε r (x - p.1 - p.2)) ((freeCutCov ε r).prod (freeCutCov ε r)) :=
    Integrable.of_bound (hc.comp (by fun_prop)).aestronglyMeasurable _ (.of_forall fun p => hb _)
  exact integral_pos_of_pos hμ (fun y => integral_pos_of_pos hμ (fun z => hpos _)
    (Integrable.of_bound (hc.comp (by fun_prop)).aestronglyMeasurable _ (.of_forall fun z => hb _))) hj.integral_prod_left

end

end Phi44Eps.Proofs.FreeField

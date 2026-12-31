module

public import SigmaModel.Proofs.Bg.Lattice.HeatDerivatives.Gaussian
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spatial derivatives of the heat flow for `PlaneHeatDerivatives`

The translated Gaussian average preserves six derivatives. The eighth moment bounds
the weighted profile norm from L7892 as used at L8186.
-/

public section

open MeasureTheory Set Filter

namespace SigmaModel.Bg.HeatDerivatives

theorem unweighted_derivative_bound {f : Amb 2 → ℝ} {B : ℝ}
    (hB : ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  intro j hj x
  calc
    ‖iteratedFDeriv ℝ j f x‖ ≤ (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖) (n := 8)) (norm_nonneg _)
    _ ≤ B := hB j hj x

@[expose] noncomputable def averagedSeries (f : Amb 2 → ℝ) (a : ℝ) (x : Amb 2) :
    FormalMultilinearSeries ℝ (Amb 2) ℝ :=
  fun j => ∫ z : Amb 2, density z • iteratedFDeriv ℝ j f (x + a • z)

private theorem averagedSeries_hasFDerivAt {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (a : ℝ) (j : ℕ) (hj : j < 6) (x : Amb 2) :
    HasFDerivAt (fun y => averagedSeries f a y j) (averagedSeries f a x (j + 1)).curryLeft x := by
  have hj' : j + 1 ≤ 6 := hj
  have hc := hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj.le)
  have hc' := hf.continuous_iteratedFDeriv (m := j + 1) (by exact_mod_cast hj')
  let _ : NormedAddCommGroup (Amb 2 →L[ℝ] (Amb 2 [×j]→L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (Amb 2 →L[ℝ] (Amb 2 [×j]→L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedSpace
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Amb 2) ℝ
  let L : (Amb 2 [×(j + 1)]→L[ℝ] ℝ) →L[ℝ] (Amb 2 →L[ℝ] (Amb 2 [×j]→L[ℝ] ℝ)) :=
    e.toLinearIsometry.toContinuousLinearMap
  have hInt : Integrable (fun z : Amb 2 => density z • iteratedFDeriv ℝ (j + 1) f
      (x + a • z)) :=
    integrable_density_smul (hc'.comp (by fun_prop)) (fun z => hB _ hj' _)
  change HasFDerivAt (fun y => ∫ z : Amb 2, density z • iteratedFDeriv ℝ j f (y + a • z))
    (L (∫ z : Amb 2, density z • iteratedFDeriv ℝ (j + 1) f (x + a • z))) x
  let F := fun y z : Amb 2 => density z • iteratedFDeriv ℝ j f (y + a • z)
  let F' := fun y z : Amb 2 => density z • L (iteratedFDeriv ℝ (j + 1) f (y + a • z))
  have hEq : (∫ z, F' x z) = L (∫ z : Amb 2, density z • iteratedFDeriv ℝ (j + 1) f
      (x + a • z)) := by
    simpa only [F', map_smul] using ContinuousLinearMap.integral_comp_comm L hInt
  have hcF (y : Amb 2) : Continuous (F y) :=
    continuous_density.smul (hc.comp (by fun_prop))
  have hmF' : AEStronglyMeasurable (F' x) volume := by
    simpa only [F', Function.comp_apply, map_smul] using
      L.continuous.comp_aestronglyMeasurable hInt.aestronglyMeasurable
  have hD : HasFDerivAt (fun y => ∫ z, F y z) (∫ z, F' x z) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
      (Eventually.of_forall fun y => (hcF y).aestronglyMeasurable)
      (integrable_density_smul (hc.comp (by fun_prop)) (fun z => hB _ hj.le _))
      hmF'
      (ae_of_all _ fun z y _ => ?_) (integrable_density.mul_const B)
      (ae_of_all _ fun z y _ => ?_)
    · change ‖density z • (iteratedFDeriv ℝ (j + 1) f (y + a • z)).curryLeft‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (density_nonneg z),
        ContinuousMultilinearMap.curryLeft_norm]
      exact mul_le_mul_of_nonneg_left (hB _ hj' _) (density_nonneg z)
    · have hd := hf.ftaylorSeries.fderiv j (by exact_mod_cast hj) (y + a • z)
      exact (hd.comp y ((hasFDerivAt_id y).add_const (a • z))).const_smul (density z)
  exact hEq ▸ hD

private theorem planeHeat_taylor {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    HasFTaylorSeriesUpTo 6 (planeHeat t f) (averagedSeries f (Real.sqrt t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    let L := (continuousMultilinearCurryFin0 ℝ (Amb 2) ℝ).toLinearIsometry.toContinuousLinearMap
    have hInt : Integrable (fun z : Amb 2 => density z • iteratedFDeriv ℝ 0 f
        (x + Real.sqrt t • z)) :=
      integrable_density_smul (by
        have hc := hf.continuous_iteratedFDeriv (m := 0) (by decide)
        exact hc.comp (by fun_prop)) (fun z => hB _ (by decide) _)
    change L (∫ z : Amb 2, density z • iteratedFDeriv ℝ 0 f (x + Real.sqrt t • z)) = _
    rw [← ContinuousLinearMap.integral_comp_comm L hInt, planeHeat_eq_scaled f x ht]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp [L, iteratedFDeriv_zero_eq_comp, smul_eq_mul]
  · intro j hj x
    exact averagedSeries_hasFDerivAt hf hB _ j (by exact_mod_cast hj) x
  · intro j hj
    have hj' : j ≤ 6 := by exact_mod_cast hj
    have hc := hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj')
    apply continuous_of_dominated (F := fun x z : Amb 2 =>
      density z • iteratedFDeriv ℝ j f (x + Real.sqrt t • z)) (bound := fun z => density z * B)
    · exact fun x => (continuous_density.smul (hc.comp (by fun_prop))).aestronglyMeasurable
    · intro x
      refine ae_of_all _ fun z => ?_
      rw [norm_smul, Real.norm_of_nonneg (density_nonneg z)]
      exact mul_le_mul_of_nonneg_left (hB _ hj' _) (density_nonneg z)
    · exact integrable_density.mul_const B
    · refine ae_of_all _ fun z => ?_
      have hTranslate : Continuous (fun x : Amb 2 => x + Real.sqrt t • z) := by fun_prop
      exact (continuous_const : Continuous (fun _ : Amb 2 => density z)).smul
        (hc.comp hTranslate)

theorem planeHeat_contDiff_and_iteratedFDeriv {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 6 (planeHeat t f) ∧ ∀ j ≤ 6, ∀ x,
      iteratedFDeriv ℝ j (planeHeat t f) x = averagedSeries f (Real.sqrt t) x j := by
  have h := planeHeat_taylor hf hB ht
  exact ⟨h.contDiff, fun j hj x => (h.eq_iteratedFDeriv (by exact_mod_cast hj) x).symm⟩

private theorem weight_at_translate (t : ℝ) (ht : 0 ≤ t) (x z : Amb 2) :
    (1 + ‖x‖) ^ 8 ≤
      ((1 + ‖x + Real.sqrt t • z‖) ^ 8 * (1 + ‖z‖) ^ 8) * (1 + t) ^ 4 := by
  have htriangle : ‖x‖ ≤ ‖x + Real.sqrt t • z‖ + Real.sqrt t * ‖z‖ := by
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
      using norm_sub_le (x + Real.sqrt t • z) (Real.sqrt t • z)
  have hscale : 1 + Real.sqrt t * ‖z‖ ≤ Real.sqrt (1 + t) * (1 + ‖z‖) := by
    rw [mul_add, mul_one]
    exact add_le_add (Real.one_le_sqrt.mpr (by linarith))
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg z))
  have hprod : 1 + ‖x‖ ≤ (1 + ‖x + Real.sqrt t • z‖) * (1 + Real.sqrt t * ‖z‖) := by
    nlinarith [mul_nonneg (norm_nonneg (x + Real.sqrt t • z))
      (mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg z))]
  have hs : Real.sqrt (1 + t) ^ 8 = (1 + t) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖)
    (hprod.trans (mul_le_mul_of_nonneg_left hscale (by positivity))) 8
  simpa only [mul_pow, hs, mul_left_comm, mul_comm, mul_assoc] using h

noncomputable def weightConstant : ℝ :=
  max 1 (∫ z : Amb 2, density z * (1 + ‖z‖) ^ 8)

theorem weightConstant_pos : 0 < weightConstant :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem weighted_spatial_bound {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ 6) (x : Amb 2) :
    (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (planeHeat t f) x‖ ≤
      weightConstant * B * (1 + t) ^ 4 := by
  have hu := unweighted_derivative_bound hB
  rw [(planeHeat_contDiff_and_iteratedFDeriv hf hu ht).2 j hj x]
  let g : Amb 2 → _ := fun z => density z • iteratedFDeriv ℝ j f (x + Real.sqrt t • z)
  let w : Amb 2 → ℝ := fun z => density z * (1 + ‖z‖) ^ 8
  let K : ℝ := B * (1 + t) ^ 4
  have hc := hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  have hg : Integrable g := integrable_density_smul (hc.comp (by fun_prop)) (fun z => hu j hj _)
  change (1 + ‖x‖) ^ 8 * ‖∫ z, g z‖ ≤ _
  calc
    (1 + ‖x‖) ^ 8 * ‖∫ z, g z‖ ≤ (1 + ‖x‖) ^ 8 * ∫ z, ‖g z‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm g) (by positivity)
    _ = ∫ z, (1 + ‖x‖) ^ 8 * ‖g z‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ z, K * w z := by
      refine integral_mono (hg.norm.const_mul _) (integrable_density_weight.const_mul K) ?_
      intro z
      let y := x + Real.sqrt t • z
      change (1 + ‖x‖) ^ 8 * ‖density z • iteratedFDeriv ℝ j f y‖ ≤ K * w z
      rw [norm_smul, Real.norm_of_nonneg (density_nonneg z)]
      calc
        _ = density z * ((1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f y‖) := by ring
        _ ≤ density z * (((1 + ‖y‖) ^ 8 * (1 + ‖z‖) ^ 8) * (1 + t) ^ 4 *
            ‖iteratedFDeriv ℝ j f y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (weight_at_translate t ht x z) (norm_nonneg _))
            (density_nonneg z)
        _ = w z * (1 + t) ^ 4 * ((1 + ‖y‖) ^ 8 * ‖iteratedFDeriv ℝ j f y‖) := by
          simp only [w]
          ring
        _ ≤ w z * (1 + t) ^ 4 * B := by
          apply mul_le_mul_of_nonneg_left (hB j hj y)
          exact mul_nonneg (mul_nonneg (density_nonneg z) (by positivity)) (by positivity)
        _ = K * w z := by simp only [K]; ring
    _ = (∫ z, w z) * K := by rw [integral_const_mul, mul_comm]
    _ ≤ weightConstant * B * (1 + t) ^ 4 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SigmaModel.Bg.HeatDerivatives

module

public import KPZ.Defs.MatrixMeasurements
public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Sec07.Tests.Bound
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Sec07.Tests.Replacement
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The samplewise bound from the centered field expansion. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.NormalizedTest

private theorem abs_le_spatial_norm {f : Plane → ℝ} (hf : spatialCnNorm 0 f < ⊤)
    (x : Plane) : |f x| ≤ (spatialCnNorm 0 f).toReal := by
  simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
    Foundations.HeatDuhamel.norm_iterated_le_toReal (i := 0) le_rfl hf x

theorem sample_error {l : ℝ≥0∞} (hl₀ : 0 < l) (hlt : l < ⊤)
    {h : Plane → ℝ} (hhc : Continuous h) (hper : IsPeriodic l h)
    {H L : Height} (hHp : IsPeriodic l H) {Q : Plane → ℝ} (hQc : Continuous Q)
    {s v K : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hs₂ : s^2 = v) (hv : 0 < v) (hK : 0 ≤ K) :
    let μ := (volume : Measure Plane).restrict (cell l)
    let w := periodize l (heatKernel 1)
    let F := center l H
    let err := fun x => F x - s * L x - v * Q x
    let a := (spatialCnNorm 0 L).toReal
    let b := (spatialCnNorm 0 Q).toReal
    let c := (s^3)⁻¹ * (spatialCnNorm 0 err).toReal
    let m := 1+a+b+c
    IsFiniteMeasure μ → Integrable h μ → Integrable w μ → (∀ x, 0 ≤ w x) →
    (∫ x, w x ∂μ) = 1 → (∫ x, h x ∂μ) = 0 →
    (∫ x, |h x| ∂μ) ≤ K → (∀ x, |h x| ≤ K*w x) →
    spatialCnNorm 0 L < ⊤ → spatialCnNorm 0 Q < ⊤ → spatialCnNorm 0 err < ⊤ →
    |normalizedHeightTest l h H - s*(∫ x, h x*L x ∂μ) - v*
      ((∫ x, h x*Q x ∂μ) + (1/2 : ℝ)*(∫ x, h x*(L x)^2 ∂μ) -
        (∫ x, h x*L x ∂μ)*(∫ x, w x*L x ∂μ))| ≤ 28*K*s^3*m^3 := by
    intro μ w F err a b c m hfin hhi hwi hw₀ hmass hz' hKh hKw hlω hqω heω
    have herr (x : Plane) : err x = F x - s*L x - v*Q x := rfl
    have ha₀ : 0 ≤ a := ENNReal.toReal_nonneg
    have hb₀ : 0 ≤ b := ENNReal.toReal_nonneg
    have hc₀ : 0 ≤ c := by dsimp only [c]; positivity
    have hm : 1 ≤ m := by dsimp only [m]; linarith only [ha₀,hb₀,hc₀]
    have hwabs : (∫ x, |w x| ∂μ) = 1 := by
      have he (x : Plane) := abs_of_nonneg (hw₀ x)
      simpa only [he] using hmass
    have hs3le : s^3 ≤ s^2 := by nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs₁)]
    have hs2le : s^2 ≤ s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
    have hce : (spatialCnNorm 0 err).toReal = s^3*c := by
      dsimp only [c]
      field_simp [hs.ne']
    have hvb (x : Plane) : |F x| ≤ s*m := by
      have h := abs_le_spatial_norm heω x
      change |err x| ≤ _ at h
      rw [hce] at h
      have heq : F x = s*L x + v*Q x + err x := by rw [herr]; ring
      rw [heq]
      have hLx : |L x| ≤ a := abs_le_spatial_norm hlω x
      have hQx : |Q x| ≤ b := abs_le_spatial_norm hqω x
      have htri := (abs_add_le (s*L x + v*Q x) (err x)).trans
        (add_le_add_left (abs_add_le (s*L x) (v*Q x)) _)
      rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hv, ← hs₂] at htri
      rw [← hs₂]
      refine htri.trans ?_
      dsimp only [m]
      nlinarith only [h, mul_le_mul_of_nonneg_left hLx hs.le,
        mul_le_mul_of_nonneg_left hQx (sq_nonneg s),
        mul_le_mul_of_nonneg_right hs2le hb₀,
        mul_le_mul_of_nonneg_right (hs3le.trans hs2le) hc₀, hs.le]
    have hlb (x : Plane) : |s*L x| ≤ s*m := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left ((abs_le_spatial_norm hlω x).trans
        (show a ≤ m by dsimp only [m]; linarith only [hb₀,hc₀])) hs.le
    have hdif (x : Plane) : |F x-s*L x| ≤ s^2*m := by
      have heq : F x-s*L x = v*Q x+err x := by rw [herr]; ring
      rw [heq]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_pos hv, ← hs₂]
      have hq : |Q x| ≤ b := abs_le_spatial_norm hqω x
      have he := abs_le_spatial_norm heω x
      change |err x| ≤ (spatialCnNorm 0 err).toReal at he
      rw [hce] at he
      dsimp only [m]
      nlinarith only [he, mul_le_mul_of_nonneg_left hq (sq_nonneg s),
        mul_le_mul_of_nonneg_right hs3le hc₀, mul_nonneg (sq_nonneg s) ha₀, sq_nonneg s]
    have hqbound (x : Plane) : |v*Q x| ≤ v*b := by
      rw [abs_mul, abs_of_pos hv]
      exact mul_le_mul_of_nonneg_left (abs_le_spatial_norm hqω x) hv.le
    have hres (x : Plane) : |F x-s*L x-v*Q x| ≤ s^3*m := by
      have he := abs_le_spatial_norm heω x
      change _ ≤ (spatialCnNorm 0 err).toReal at he
      rw [hce] at he
      exact he.trans (mul_le_mul_of_nonneg_left
        (show c ≤ m by dsimp only [m]; linarith only [ha₀,hb₀]) (by positivity))
    have ht := test_taylor hhi hwi hw₀ hmass hz' hK hKh hKw
      (F).continuous.measurable (by positivity : 0 ≤ s*m) hvb
    have hr := test_replacement hhi hwi (F).continuous.measurable
      (measurable_const.mul (L).continuous.measurable)
      (measurable_const.mul hQc.measurable)
      hK (by positivity : 0 ≤ s*m) (by positivity : 0 ≤ s^2*m)
      (by positivity : 0 ≤ s^3*m) hKh hwabs.le hvb hlb hqbound hdif hres
    rw [← test_center_quotient hl₀ hlt hhc hper hHp] at ht
    have hsum := (abs_sub_le _ _ _).trans (add_le_add ht hr)
    have eq (a : ℝ) (g F : Plane → ℝ) :
        (∫ x, g x*(a*F x) ∂μ) = a*(∫ x, g x*F x ∂μ) := by
      simp_rw [mul_left_comm _ a, integral_const_mul]
    have eq₂ : (∫ x, h x*(s*L x)^2 ∂μ) =
        s^2*(∫ x, h x*(L x)^2 ∂μ) := by
      simp_rw [mul_pow, eq]
    simp only [Pi.mul_apply] at hsum
    rw [eq₂, eq s h, eq s w, eq v h, hs₂] at hsum
    have heq : normalizedHeightTest l h H - s*(∫ x, h x*L x ∂μ) - v*
        ((∫ x, h x*Q x ∂μ) + (1/2 : ℝ)*(∫ x, h x*(L x)^2 ∂μ) -
          (∫ x, h x*L x ∂μ)*(∫ x, w x*L x ∂μ)) = normalizedHeightTest l h (H) -
        (s*(∫ x, h x*L x ∂μ) + v*(∫ x, h x*Q x ∂μ) +
          1/2*(v*(∫ x, h x*(L x)^2 ∂μ)) -
          s*(∫ x, h x*L x ∂μ)*(s*(∫ x, w x*L x ∂μ))) := by
      rw [← hs₂]
      ring
    rw [heq]
    refine hsum.trans ?_
    have hkm : 0 ≤ K*s^3 := by positivity
    have hm₁ : m ≤ m^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hm) (sub_nonneg.mpr hm)]
    have hm₂ : m^2 ≤ m^3 := by nlinarith only [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)]
    rw [← hs₂]
    nlinarith only [mul_le_mul_of_nonneg_left hm₁ hkm, mul_le_mul_of_nonneg_left hm₂ hkm]

end KPZ.NormalizedTest

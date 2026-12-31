module

public import KPZ.Proofs.Sec06.Expansion.TrialComparisonTools
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! Exact contraction of a finite-period free row under its lifted Gaussian
reference marginals (Steps 4 and 5 of the proof of Theorem 6.4). -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

open Foundations Trial

/-- The expected value of a periodic test is invariant under the free
backward transition when its reference marginal advances in time. -/
public theorem freeTransfer_integral_lifted {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hp : IsPeriodicTest l f) {U : ℝ} (hU : 0 < U)
    (hb : ∀ X, |f X| ≤ U) :
    (∫ Z, freeTransfer l r t f Z ∂freeTupleLaw n t) = ∫ X, f X ∂freeTupleLaw n r := by
  let g (X : Fin n → Plane) := U⁻¹ * f X
  have hg : Measurable g := hf.const_mul _
  have hgp : IsPeriodicTest l g := fun β hβ X => congrArg (U⁻¹ * ·) (hp β hβ X)
  have hgb (X) : |g X| ≤ 1 := by
    dsimp only [g]
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hU.le),← div_eq_inv_mul,div_le_one₀ hU]
    exact hb X
  have hh := freePositionTransfer l hl n r r t hr le_rfl hrt g hg hgp hgb
  have hπ := (projectedPositionVariation.1 l hl hlt n).1
  have hfree := hh.2.2.2.2.1
  change (∫ Z, freeTransfer l r t g Z ∂(freeTupleLaw n t).map (projectPositions l)) =
    ∫ X, g X ∂(freeTupleLaw n r).map (projectPositions l) at hfree
  rw [integral_map hπ.aemeasurable hh.2.1.aestronglyMeasurable,integral_map hπ.aemeasurable hg.aestronglyMeasurable] at hfree
  simp_rw [OneStep.projection_test projectedPositionVariation hl hlt hh.2.2.1,
    OneStep.projection_test projectedPositionVariation hl hlt hgp] at hfree
  have hf' : f = fun X => U * g X := funext fun X => by
    dsimp only [g]
    rw [← mul_assoc,mul_inv_cancel₀ hU.ne',one_mul]
  have hrow (Z : Fin n → Plane) : freeTransfer l r t f Z = U * freeTransfer l r t g Z := by
    rw [← transferKernel_integral hr f hf,← transferKernel_integral hr g hg,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => congrFun hf' X)
  simp_rw [hrow,integral_const_mul,hfree]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun X => (congrFun hf' X).symm)

public theorem freeTransfer_absIntegral_le {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hp : IsPeriodicTest l f) {U : ℝ} (hU : 0 < U)
    (hb : ∀ X, |f X| ≤ U) :
    (∫ Z, |freeTransfer l r t f Z| ∂freeTupleLaw n t) ≤ ∫ X, |f X| ∂freeTupleLaw n r := by
  let g (X : Fin n → Plane) := |f X|
  have hg : Measurable g := continuous_abs.measurable.comp hf
  have hgp : IsPeriodicTest l g := fun β hβ X => congrArg abs (hp β hβ X)
  have hgb (X) : |g X| ≤ U := (abs_abs _).trans_le (hb X)
  have hFg (Z : Fin n → Plane) : |freeTransfer l r t f Z| ≤ freeTransfer l r t g Z := by
    rw [← transferKernel_integral hr f hf,← transferKernel_integral hr g hg,← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs,g] using norm_integral_le_integral_norm
      (μ := transferKernel l n ((r,t),Z)) f
  let _ := freeTupleLaw_probability (hr.trans_le hrt) n
  obtain ⟨hF,hFb⟩ := freeTransfer_finite_measurable_bound hl hlt (t := t) hr hf hb
  obtain ⟨hG,hGb⟩ := freeTransfer_finite_measurable_bound hl hlt (t := t) hr hg hgb
  have hI {h : (Fin n → Plane) → ℝ} (hm : Measurable h) (hb : ∀ X, |h X| ≤ U) :
      Integrable h (freeTupleLaw n t) := Integrable.of_bound hm.aestronglyMeasurable U
        (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hb X))
  exact (integral_mono (hI hF hFb).abs (hI hG hGb) hFg).trans_eq
    (freeTransfer_integral_lifted hl hlt hr hrt hg hgp hU hgb)

end KPZ.Expansion

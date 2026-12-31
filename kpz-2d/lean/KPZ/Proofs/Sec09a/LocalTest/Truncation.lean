module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Truncating a correlated test

The first estimate in Step 4 of the proof of Lemma 9.10.
The mixed third moment bounds the loss in covariance when the test mass is truncated.
-/

open Filter MeasureTheory

namespace KPZ.LocalTest

private theorem truncation_loss {κ m : ℝ} (hκ : 0 < κ) (hm : 0 ≤ m) :
    m - min m (2 * κ⁻¹ ^ 2) ≤ κ ^ 2 * m ^ 2 / 2 := by
  by_cases h : m ≤ 2 * κ⁻¹ ^ 2
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right (le_of_not_ge h)]
    have heq : (κ ^ 2 / 2) * (2 * κ⁻¹ ^ 2) = 1 := by
      field_simp [hκ.ne']
    have hprod := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ κ ^ 2 / 2 by positivity)
    rw [heq] at hprod
    nlinarith [mul_le_mul_of_nonneg_right hprod hm, inv_nonneg.mpr hκ.le]

/-- The covariance with the truncated test retains at least half the matching covariance.
All real integrals appearing in the estimate have integrable arguments. -/
public theorem truncated_match_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : ℝ} (hκ : 0 < κ) {Z M : Ω → ℝ}
    (hZ : Integrable Z P) (hM : Integrable M P)
    (hZ₀ : 0 ≤ᵐ[P] Z) (hM₀ : 0 ≤ᵐ[P] M)
    (hZM : Integrable (fun ω => Z ω * M ω) P)
    (hZM₂ : Integrable (fun ω => Z ω * M ω ^ 2) P)
    (hcov : κ ≤ (∫ ω, Z ω * M ω ∂P) - (∫ ω, Z ω ∂P) * ∫ ω, M ω ∂P)
    (hthird : (∫ ω, Z ω * M ω ^ 2 ∂P) ≤ κ⁻¹) :
    let f := fun ω => min (M ω) (2 * κ⁻¹ ^ 2)
    Integrable f P ∧ Integrable (fun ω => Z ω * f ω) P ∧
      κ / 2 ≤ (∫ ω, Z ω * f ω ∂P) - (∫ ω, Z ω ∂P) * ∫ ω, f ω ∂P := by
  let f := fun ω => min (M ω) (2 * κ⁻¹ ^ 2)
  have hc : 0 ≤ 2 * κ⁻¹ ^ 2 := by positivity
  have hf₀ : 0 ≤ᵐ[P] f := hM₀.mono fun ω hω => le_min hω hc
  have hle : f ≤ᵐ[P] M := Eventually.of_forall fun _ => min_le_left _ _
  have hf : Integrable f P := hM.mono' (hM.aemeasurable.min aemeasurable_const).aestronglyMeasurable
    (by filter_upwards [hf₀, hle] with ω h₀ h; rwa [Real.norm_of_nonneg h₀])
  have hZf : Integrable (fun ω => Z ω * f ω) P :=
    hZM.mono' (hZ.aestronglyMeasurable.mul hf.aestronglyMeasurable) (by
      filter_upwards [hZ₀, hf₀, hle] with ω hZω hfω hω
      rw [Real.norm_of_nonneg (mul_nonneg hZω hfω)]
      exact mul_le_mul_of_nonneg_left hω hZω)
  have hdiff : (∫ ω, Z ω * M ω ∂P) - (∫ ω, Z ω * f ω ∂P) ≤
      (κ ^ 2 / 2) * (∫ ω, Z ω * M ω ^ 2 ∂P) := by
    rw [← integral_sub hZM hZf, ← integral_const_mul]
    apply integral_mono_ae (hZM.sub hZf) (hZM₂.const_mul _)
    filter_upwards [hZ₀, hM₀] with ω hZω hMω
    dsimp only [Pi.sub_apply]
    have h := mul_le_mul_of_nonneg_left (truncation_loss hκ hMω) hZω
    dsimp [f]
    nlinarith only [h]
  have hmean := integral_mono_ae hf hM hle
  have hz : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg_of_ae hZ₀
  have hμ := mul_le_mul_of_nonneg_left hmean hz
  have hh := mul_le_mul_of_nonneg_left hthird (show 0 ≤ κ ^ 2 / 2 by positivity)
  have hκinv : (κ ^ 2 / 2) * κ⁻¹ = κ / 2 := by field_simp [hκ.ne']
  rw [hκinv] at hh
  exact ⟨hf, hZf, by linarith⟩

end KPZ.LocalTest

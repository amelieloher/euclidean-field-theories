module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.TwoGrad.ClippingError

/-!
# Restricted moments of the two transferred rows

The normalization of the intermediate gradient cancels the
factor (ℓᵢ²) in the weighted estimate from (T2).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- Integrating the two localized conditional row bounds over a
clipping event gives their contributions to (5182). -/
public theorem rare_row_moments_le {X : Type*} [Fintype X] {ν : Measure (X → ℝ)}
    (E : Set (X → ℝ)) (G₁ G₂ : (X → ℝ) → ℂ) (s K B : ℝ)
    (hs : 0 < s) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (h₁ : MemLp G₁ 2 ν) (h₂ : MemLp G₂ 2 ν)
    (F : (X → ℝ) → ℝ≥0∞) (hF : AEMeasurable F ν)
    (hInt : (∫⁻ ψ in E, F ψ ∂ν) ≤ ENNReal.ofReal B)
    (hRow : ∀ᵐ ψ ∂ν, ‖G₁ ψ‖ₑ ^ 2 ≤ ENNReal.ofReal (K * s ^ 2) * F ψ ∧
      ‖G₂ ψ‖ₑ ^ 2 ≤ ENNReal.ofReal K * F ψ) :
    (∫ ψ in E, ‖((s⁻¹ : ℝ) : ℂ) * G₁ ψ‖ ^ 2 ∂ν) ≤ K * B ∧
    (∫ ψ in E, ‖G₂ ψ‖ ^ 2 ∂ν) ≤ K * B := by
  have hc : ‖((s⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (s⁻¹ ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hs.le)]
  have he : ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (K * s ^ 2) = ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
  have hG₁ : ∀ᵐ ψ ∂ν, ‖((s⁻¹ : ℝ) : ℂ) * G₁ ψ‖ₑ ^ 2 ≤ ENNReal.ofReal K * F ψ := by
    filter_upwards [hRow] with ψ hψ
    rw [enorm_mul, mul_pow, hc]
    exact (mul_le_mul' le_rfl hψ.1).trans_eq (by rw [← mul_assoc, he])
  have hG₂ : ∀ᵐ ψ ∂ν, ‖G₂ ψ‖ₑ ^ 2 ≤ ENNReal.ofReal K * F ψ := hRow.mono fun _ h => h.2
  have hbound (G : (X → ℝ) → ℂ) (hG : MemLp G 2 ν)
      (hR : ∀ᵐ ψ ∂ν, ‖G ψ‖ₑ ^ 2 ≤ ENNReal.ofReal K * F ψ) :
      (∫ ψ in E, ‖G ψ‖ ^ 2 ∂ν) ≤ K * B := by
    refine event_sqNorm_real_le E hG (mul_nonneg hK hB) ?_
    calc
      _ ≤ ∫⁻ ψ in E, ENNReal.ofReal K * F ψ ∂ν := lintegral_mono_ae (ae_restrict_of_ae hR)
      _ = ENNReal.ofReal K * ∫⁻ ψ in E, F ψ ∂ν := lintegral_const_mul'' _ hF.restrict
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := mul_le_mul' le_rfl hInt
      _ = _ := (ENNReal.ofReal_mul hK).symm
  exact ⟨hbound _ (h₁.const_mul _) hG₁, hbound G₂ h₂ hG₂⟩

end Phi44.Proofs.TwoGrad

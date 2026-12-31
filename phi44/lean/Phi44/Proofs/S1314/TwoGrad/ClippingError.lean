module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.TwoGrad.RareEventClip
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Error from the smooth approximation and clipping

The small form-norm approximation contributes a global (L²)
error. The actual clipping is confined to the events of
line 5260, giving the factor in (5182).
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem pairing_swap {X Y : Type*} [Fintype Y] {μ : Measure (X → ℝ)}
    (u v : (X → ℝ) → Y → ℂ) : l2InnerField μ u v = conj (l2InnerField μ v u) := by
  unfold l2InnerField
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun φ => by simp only [map_sum, map_mul, Complex.conj_conj, mul_comm]

/-- Pairing difference from the smooth approximation and the
clipping, before bounding each rare-event second moment. -/
public theorem clipping_pairing_error_le {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} (v q p u : (X → ℝ) → Y → ℂ)
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) (hq : ∀ i, MemLp (fun φ => q φ i) 2 μ)
    (hp : ∀ i, MemLp (fun φ => p φ i) 2 μ) (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ)
    (E : Y → Set (X → ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hEq : ∀ i φ, φ ∉ E i → q φ i = p φ i) (hB : ∀ i φ, ‖q φ i - p φ i‖ ≤ ‖q φ i‖) :
    ‖l2InnerField μ v u - l2InnerField μ p u‖ ≤
      Real.sqrt (sqNormField μ (q - v)).toReal * Real.sqrt (sqNormField μ u).toReal +
      Real.sqrt (sqNormField μ q).toReal * Real.sqrt (∑ i, ∫ φ in E i, ‖u φ i‖ ^ 2 ∂μ) := by
  have he (f g : (X → ℝ) → Y → ℂ) (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ)
      (hg : ∀ i, MemLp (fun φ => g φ i) 2 μ) :
      l2InnerField μ f u - l2InnerField μ g u = l2InnerField μ (fun φ i => f φ i - g φ i) u := by
    rw [pairing_swap f u, pairing_swap g u, ← map_sub, pairing_swap (fun φ i => f φ i - g φ i) u]
    congr 1
    simpa only [one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using
      (l2InnerField_lincomb hu hf hg 1 (-1)).symm
  have hsplit : l2InnerField μ v u - l2InnerField μ p u =
      l2InnerField μ (fun φ i => v φ i - q φ i) u + l2InnerField μ (fun φ i => q φ i - p φ i) u := by
    rw [← he v q hv hq, ← he q p hq hp]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [hsplit]
  have hN : sqNormField μ (fun φ i => v φ i - q φ i) = sqNormField μ (q - v) := by
    apply lintegral_congr
    intro φ
    exact Finset.sum_congr rfl fun i _ => by exact congrArg (· ^ (2 : ℕ)) (enorm_sub_rev (v φ i) (q φ i))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← hN]
    exact norm_l2InnerField_le (fun i => (hv i).sub (hq i)) hu
  · exact field_clip_pairing_le hq hp hu E hE (fun i => ae_of_all _ (hEq i)) (fun i => ae_of_all _ (hB i))

/-- The real squared norm on an event is bounded by the
restricted lower-integral bound, for square-integrable data. -/
public theorem event_sqNorm_real_le {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    (E : Set (X → ℝ)) {v : (X → ℝ) → ℂ} (hv : MemLp v 2 μ)
    {K : ℝ} (hK : 0 ≤ K) (h : (∫⁻ φ in E, ‖v φ‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal K) :
    (∫ φ in E, ‖v φ‖ ^ 2 ∂μ) ≤ K := by
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hK, OneForm.sqNormReal (hv.restrict E)] at h'
  exact h'

end Phi44.Proofs.TwoGrad

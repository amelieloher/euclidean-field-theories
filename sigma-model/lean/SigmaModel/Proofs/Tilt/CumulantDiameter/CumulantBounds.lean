module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.Moments
public import SigmaModel.Proofs.Tilt.CumulantDiameter.VariationMoments
import SigmaModel.Proofs.Entropy.Cumulant.Perturbation

/-! Bounds for the cumulant partition polynomial in `TiltCumulantDiameter`, P2:L5251–5254. -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltCumulantDiameter

noncomputable section

/-- The moment bound for the partition polynomial gives a uniform bound on the cumulant. -/
theorem exists_cumulant_bound (p : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K > (0 : ℝ), ∀ (Ω : Type) [TopologicalSpace Ω] [CompactSpace Ω]
      [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : Fin p → Ω → ℂ) (_ : ∀ i, Continuous (Y i)),
      (∀ i, (∫ q, ‖Y i q‖ ^ (2 * p) ∂μ) ≤ T) → ‖Bg.jointCumulant μ Y‖ ≤ K := by
  let Q := 1 + (1 + p * T)
  let a (P : Finpartition (univ : Finset (Fin p))) :=
    (-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)
  let K := ∑ P : Finpartition (univ : Finset (Fin p)), ‖a P‖ * Q ^ P.parts.card
  refine ⟨1 + K, by dsimp [K, Q]; positivity, ?_⟩
  intro Ω _ _ _ _ μ _ Y hY hm
  refine (show ‖Bg.jointCumulant μ Y‖ ≤ K from ?_).trans (by linarith)
  unfold Bg.jointCumulant
  refine (norm_sum_le _ _).trans (sum_le_sum fun P _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (Finset.norm_prod_le _ _).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun s _ => (subproduct_moments Y hY hT hm s).2.2.2)

/-- The subproduct TV estimate controls the cumulant when its comparison value vanishes. -/
theorem exists_cumulant_tv_bound (p : ℕ) (hp : 0 < p) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K > (0 : ℝ), ∀ (Ω : Type) [TopologicalSpace Ω] [CompactSpace Ω]
      [MeasurableSpace Ω] [BorelSpace Ω] (μ ν : ProbabilityMeasure Ω)
      (Y : Fin p → Ω → ℂ) (_ : ∀ i, Continuous (Y i)),
      (∀ i, (∫ q, ‖Y i q‖ ^ (2 * p) ∂(μ : Measure Ω)) ≤ T) →
      (∀ i, (∫ q, ‖Y i q‖ ^ (2 * p) ∂(ν : Measure Ω)) ≤ T) →
      Bg.jointCumulant (ν : Measure Ω) Y = 0 →
      ∀ δ D : ℝ, 0 ≤ δ → 0 < D →
      Bg.tv (μ : Measure Ω) (ν : Measure Ω) ≤ ENNReal.ofReal δ →
      ‖Bg.jointCumulant (μ : Measure Ω) Y‖ ≤ K * (D * δ + 1 / D) := by
  let B := 1 + p * T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C, hC, hperturb⟩ := EntropyCumulantPerturbation.proof p (1 + B) hp (by positivity)
  refine ⟨2 * C * (1 + B), by positivity, ?_⟩
  intro Ω _ _ _ _ μ ν Y hY hm hn hzero δ D hδ hD hTV
  have herr : 0 ≤ 2 * D * δ + (B + B) / D := by positivity
  have h := hperturb Ω Ω μ ν Y Y _ herr (fun s => by
    obtain ⟨hi, hi₂, hAi, hMi⟩ := subproduct_moments Y hY hT hm s
    obtain ⟨hj, hj₂, hAj, hMj⟩ := subproduct_moments Y hY hT hn s
    refine ⟨hi, hj, hMi, hMj, ?_⟩
    apply norm_integral_sub_le_of_tv_of_integral_sq μ ν _
      (continuous_finsetProd _ fun i _ => hY i).stronglyMeasurable
      hi hj hi₂ hj₂ hδ hD hTV hAi hAj)
  rw [hzero, sub_zero] at h
  refine h.trans ?_
  calc
    _ = 2 * C * (D * δ + B / D) := by ring
    _ ≤ 2 * C * ((1 + B) * (D * δ + 1 / D)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add, mul_one_div]
      apply add_le_add
      · exact le_mul_of_one_le_left (by positivity) (by linarith)
      · gcongr
        linarith
    _ = _ := by ring

end

end SigmaModel.TiltCumulantDiameter

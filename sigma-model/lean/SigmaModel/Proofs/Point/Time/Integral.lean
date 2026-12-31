module

public import SigmaModel.Proofs.Point.Time.Anchor

/-! PointTimeIntegral (L7867–L7872). The anchor estimate and monotonicity
give the comparison at every fixed multiple of the unit of time. -/

public section

open MeasureTheory Real
open SigmaModel.PointTime

namespace SigmaModel

theorem PointTimeIntegral.proof : PointTimeIntegral.Stmt := by
  intro n hn a ha l hl A B₀ hB₀ hrelative
  obtain ⟨ε, c₀, C₀, β₀, hε, _, hc₀, hβ₀, hAnchor⟩ :=
    PointTimeAnchor.proof n hn a ha l hl A B₀ hB₀ hrelative
  refine ⟨β₀, hβ₀, ?_⟩
  intro K hK
  let m := min K (ε ^ 2)
  have hm : 0 < m := lt_min hK (by positivity)
  refine ⟨c₀ * m, (1 + K) * C₀, mul_pos hc₀ hm, ?_⟩
  intro β hβ R μ _ hμ
  let τ := tBeta n β
  let T := ε ^ 2 * τ
  let S := K * τ
  let b := β ^ (-harmonicExponent n l)
  let v := fun t => corrHarmonic μ l t (0 : Site R R) 0
  have hβp : 0 < β := hβ₀.trans_le hβ
  have hτ : 0 < τ := by dsimp [τ, tBeta, rBeta]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  obtain ⟨hlo, hhi, _, _, hInt⟩ := hAnchor β hβ R μ hμ
  change c₀ * b ≤ v T at hlo
  change v T ≤ C₀ * b at hhi
  change (∫ t in (0 : ℝ)..T, v t) ≤ C₀ * (τ * b) at hInt
  obtain ⟨hcont, hnonneg, hmono⟩ := diagonal_regular μ (model_closed hn hβp hμ) l 0
  obtain ⟨hcmpLo, hcmpHi⟩ := integral_compare hcont hnonneg hmono hS.le hT.le
  change min S T * v T ≤ (∫ t in (0 : ℝ)..S, v t) at hcmpLo
  change (∫ t in (0 : ℝ)..S, v t) ≤
    (∫ t in (0 : ℝ)..T, v t) + max (S - T) 0 * v T at hcmpHi
  change IntervalIntegrable v volume 0 S ∧
    c₀ * m * (τ * b) ≤ (∫ t in (0 : ℝ)..S, v t) ∧
    (∫ t in (0 : ℝ)..S, v t) ≤ (1 + K) * C₀ * (τ * b)
  have hmin : min S T = m * τ := by
    dsimp [S, T, m]
    exact (min_mul_of_nonneg _ _ hτ.le).symm
  have hmax : max (S - T) 0 ≤ S := max_le (sub_le_self _ hT.le) hS.le
  refine ⟨hcont.intervalIntegrable 0 S, ?_, ?_⟩
  · calc
      _ = min S T * (c₀ * b) := by rw [hmin]; ring
      _ ≤ min S T * v T := mul_le_mul_of_nonneg_left hlo (le_min hS.le hT.le)
      _ ≤ _ := hcmpLo
  · calc
      _ ≤ (∫ t in (0 : ℝ)..T, v t) + max (S - T) 0 * v T := hcmpHi
      _ ≤ C₀ * (τ * b) + S * v T :=
        add_le_add hInt (mul_le_mul_of_nonneg_right hmax (hnonneg T))
      _ ≤ C₀ * (τ * b) + S * (C₀ * b) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hhi hS.le)
      _ = _ := by dsimp [S]; ring

end SigmaModel

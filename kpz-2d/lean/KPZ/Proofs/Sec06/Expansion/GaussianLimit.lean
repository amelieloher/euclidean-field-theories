module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Sec06.Expansion.Variation
import Mathlib.Algebra.Order.Floor.Semiring

/-! Gaussian tails of a variation limit obtained from finite approximants,
Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

/-- An exponential loss in the truncation length is absorbed by choosing
the length proportional to the squared radius. -/
public theorem gaussianTail_of_approximation {D A b c : ℝ} (hD : 0 ≤ D)
    (hA : 0 < A) (hb : 0 < b) (hc : 0 < c) (N₀ : ℕ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ (n : ℕ) (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
      (S : ℝ → Set (Fin n → Plane)),
      (∀ N ≥ N₀, weightedVariation 1 (P N - B) ≤ ENNReal.ofReal (D * Real.exp (-c * N))) →
      (∀ N ≥ N₀, ∀ R : ℝ, 0 ≤ R →
        (P N).totalVariation (S R) ≤ ENNReal.ofReal (D * Real.exp (A * N - b * R ^ 2))) →
      ∀ R : ℝ, 0 ≤ R →
        B.totalVariation (S R) ≤ ENNReal.ofReal (C * Real.exp (-γ * R ^ 2)) := by
  let a := b / (2 * A)
  have ha : 0 < a := div_pos hb (by positivity)
  have hAa : A * a = b / 2 := by dsimp [a]; field_simp [hA.ne']
  let γ := min (b / 2) (c * a)
  have hγ : 0 < γ := lt_min (by positivity) (mul_pos hc ha)
  let C := (D + 1) * (Real.exp (A * (N₀ + 1)) + 1)
  refine ⟨C,γ,by positivity,hγ,?_⟩
  intro n P B S hclose htail R hR
  let N := N₀ + ⌈a * R ^ 2⌉₊
  have hN : N₀ ≤ N := Nat.le_add_right _ _
  have hlo : a * R ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by
      dsimp only [N]
      push_cast
      exact le_add_of_nonneg_left (Nat.cast_nonneg N₀))
  have hhi : (N : ℝ) ≤ (N₀ : ℝ) + 1 + a * R ^ 2 := by
    have hh := Nat.ceil_lt_add_one (a := a * R ^ 2) (by positivity)
    dsimp only [N]
    push_cast
    linarith only [hh]
  have he₁ : Real.exp (A * (N : ℝ) - b * R ^ 2) ≤
      Real.exp (A * (N₀ + 1)) * Real.exp (-γ * R ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hγ' : γ ≤ b / 2 := min_le_left _ _
    nlinarith only [mul_le_mul_of_nonneg_left hhi hA.le, hAa, mul_nonneg (sq_nonneg R)
      (sub_nonneg.mpr hγ')]
  have he₂ : Real.exp (-c * (N : ℝ)) ≤ Real.exp (-γ * R ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hγ' : γ ≤ c * a := min_le_right _ _
    nlinarith only [mul_le_mul_of_nonneg_left hlo hc.le, mul_nonneg (sq_nonneg R)
      (sub_nonneg.mpr hγ')]
  have hdiff : (B - P N).totalVariation (S R) ≤ ENNReal.ofReal (D * Real.exp (-c * N)) := by
    have hmass := (measure_mono (Set.subset_univ (S R)) :
      (B - P N).totalVariation (S R) ≤ (B - P N).totalVariation univ)
    apply hmass.trans
    rw [← neg_sub, ← neg_one_smul ℝ (P N - B), ← ordinaryVariation_mass,
      weightedVariation_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    exact hclose N hN
  have hh : B = P N + (B - P N) := by abel
  calc
    B.totalVariation (S R) ≤ (P N).totalVariation (S R) + (B - P N).totalVariation (S R) := by
      conv_lhs => rw [hh]
      rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
        SignedMeasure.totalVariation_eq_variation, ← Measure.add_apply]
      exact VectorMeasure.variation_add_le _
    _ ≤ ENNReal.ofReal (D * Real.exp (A * N - b * R ^ 2)) + ENNReal.ofReal (D * Real.exp (-c * N)) :=
      add_le_add (htail N hN R hR) hdiff
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      calc
        _ ≤ D * (Real.exp (A * (N₀ + 1)) * Real.exp (-γ * R ^ 2)) + D * Real.exp (-γ * R ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left he₁ hD) (mul_le_mul_of_nonneg_left he₂ hD)
        _ = D * (Real.exp (A * (N₀ + 1)) + 1) * Real.exp (-γ * R ^ 2) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

end KPZ.Expansion

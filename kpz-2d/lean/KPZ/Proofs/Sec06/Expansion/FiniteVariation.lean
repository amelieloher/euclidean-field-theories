module

public import KPZ.Proofs.Sec06.Expansion.Polynomial
import KPZ.Proofs.Sec06.Expansion.Variation

/-! A bound at a fixed recursion length for Step 3 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

/-- At fixed length the number of terms is finite and their variation
is uniformly bounded by the transfer bounds. -/
public theorem intervalCoefficient_variation {l : ℝ≥0∞} {N n K : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m)
    (hB : ∀ m ≤ n, IsProjectedMeasure l (B m) ∧ weightedVariation 1 (B m) ≤ 1)
    (hF : ∀ i m a, i < N → m + 2 * a ≤ n → a ≤ K →
      ∀ ν : PositionMeasures (m + 2 * a), IsProjectedMeasure l ν →
        IsProjectedMeasure l (F i m a ν) ∧
        weightedVariation 1 (F i m a ν) ≤ ENNReal.ofReal M * weightedVariation 1 ν) :
    ∀ i L m j, i + L ≤ N → m + 2 * j ≤ n → j ≤ K →
      let P := intervalCoefficient F B i L m j
      IsProjectedMeasure l P ∧
      weightedVariation 1 P ≤ ENNReal.ofReal (((K + 1) * M) ^ L) := by
  intro i L
  induction L generalizing i with
  | zero =>
    intro m j _ hsize _
    dsimp only [intervalCoefficient]
    split
    · simpa only [pow_zero, ENNReal.ofReal_one] using hB m (by omega)
    · exact ⟨projected_zero l m, weightedVariation_zero 1 ▸ bot_le⟩
  | succ L ih =>
    intro m j hi hsize hj
    dsimp only
    rw [intervalCoefficient]
    have hterm (a : ℕ) (ha : a ∈ Finset.range (j + 1)) :
        IsProjectedMeasure l (F i m a (intervalCoefficient F B (i+1) L (m+2*a) (j-a))) ∧
        weightedVariation 1 (F i m a (intervalCoefficient F B (i+1) L (m+2*a) (j-a))) ≤
          ENNReal.ofReal (M * ((K + 1) * M) ^ L) := by
      have ha' := Finset.mem_range.mp ha
      have h := ih (i+1) (m+2*a) (j-a) (by omega) (by omega) (by omega)
      have h' := hF i m a (by omega) (by omega) (by omega) _ h.1
      refine ⟨h'.1, h'.2.trans ?_⟩
      rw [ENNReal.ofReal_mul hM]
      exact mul_le_mul' le_rfl h.2
    refine ⟨projected_sum _ _ (fun a ha => (hterm a ha).1), ?_⟩
    refine (weightedVariation_sum 1 _ _).trans ((Finset.sum_le_sum
      (fun a ha => (hterm a ha).2)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (j+1))]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [pow_succ']
    have hJK : (j : ℝ) ≤ K := by exact_mod_cast hj
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (add_le_add_left hJK 1) (by positivity)

/-- Include the output operator in the same fixed-length bound. -/
public theorem observationPolynomialCoefficient_variation {l : ℝ≥0∞} {N n K m : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hm : m + 2 * K ≤ n)
    (F : ℕ → (p a : ℕ) → PositionMeasures (p + 2 * a) →ₗ[ℝ] PositionMeasures p)
    (O : (a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (p : ℕ) → PositionMeasures p)
    (hB : ∀ p ≤ n, IsProjectedMeasure l (B p) ∧ weightedVariation 1 (B p) ≤ 1)
    (hF : ∀ i p a, i < N → p + 2 * a ≤ n → a ≤ K →
      ∀ ν : PositionMeasures (p + 2 * a), IsProjectedMeasure l ν →
        IsProjectedMeasure l (F i p a ν) ∧
        weightedVariation 1 (F i p a ν) ≤ ENNReal.ofReal M * weightedVariation 1 ν)
    (hO : ∀ a ≤ K, ∀ ν : PositionMeasures (m + 2 * a), IsProjectedMeasure l ν →
      IsProjectedMeasure l (O a ν) ∧ weightedVariation 1 (O a ν) ≤ ENNReal.ofReal M * weightedVariation 1 ν) :
    ∀ j ≤ K, let P := observationPolynomialCoefficient F O B N j
      IsProjectedMeasure l P ∧ weightedVariation 1 P ≤ ENNReal.ofReal (((K + 1) * M) ^ (N + 1)) := by
  intro j hj
  dsimp only [observationPolynomialCoefficient]
  have hterm (a : ℕ) (ha : a ∈ Finset.range (j + 1)) :
      IsProjectedMeasure l (O a (intervalCoefficient F B 0 N (m+2*a) (j-a))) ∧
      weightedVariation 1 (O a (intervalCoefficient F B 0 N (m+2*a) (j-a))) ≤
        ENNReal.ofReal (M * ((K+1)*M)^N) := by
    have ha' := Finset.mem_range.mp ha
    have h := intervalCoefficient_variation hM F B hB hF 0 N (m+2*a) (j-a)
      (by omega) (by omega) (by omega)
    have h' := hO a (by omega) _ h.1
    refine ⟨h'.1, h'.2.trans ?_⟩
    rw [ENNReal.ofReal_mul hM]
    exact mul_le_mul' le_rfl h.2
  refine ⟨projected_sum _ _ (fun a ha => (hterm a ha).1), ?_⟩
  refine (weightedVariation_sum 1 _ _).trans ((Finset.sum_le_sum
      (fun a ha => (hterm a ha).2)).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (j+1))]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [pow_succ']
  have hJK : (j : ℝ) ≤ K := by exact_mod_cast hj
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add_left hJK 1) (by positivity)

end KPZ.Expansion

module

public import KPZ.Proofs.Sec06.Expansion.Polynomial
import KPZ.Proofs.Sec06.Expansion.Variation

/-! The output map and error summation in Step 2 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

public theorem intervalCoefficient_sub
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (A B : (m : ℕ) → PositionMeasures m) (i L m j : ℕ) :
    intervalCoefficient F (fun p => A p - B p) i L m j =
      intervalCoefficient F A i L m j - intervalCoefficient F B i L m j := by
  induction L generalizing i m j with
  | zero =>
    simp only [intervalCoefficient]
    split <;> simp only [sub_self]
  | succ L ih =>
    simp only [intervalCoefficient, ih, map_sub, Finset.sum_sub_distrib]

private theorem weighted_output_sum_le {l : ℝ≥0∞} {m K : ℕ} {u M E : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M)
    (O : (a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (V : (a : ℕ) → PositionMeasures (m + 2 * a))
    (hO : ∀ a ≤ K, ∀ ν : PositionMeasures (m + 2 * a), IsProjectedMeasure l ν →
      weightedVariation 1 (O a ν) ≤ ENNReal.ofReal M * weightedVariation 1 ν)
    (hV : ∀ a ≤ K, IsProjectedMeasure l (V a) ∧
      ENNReal.ofReal (u ^ a) * weightedVariation 1 (V a) ≤ ENNReal.ofReal E) :
    weightedVariation 1 (∑ a ∈ Finset.range (K + 1), u ^ a • O a (V a)) ≤
      ENNReal.ofReal ((K + 1) * M * E) := by
  have hterm (a : ℕ) (ha : a ∈ Finset.range (K + 1)) :
      weightedVariation 1 (u ^ a • O a (V a)) ≤ ENNReal.ofReal (M * E) := by
    have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [weightedVariation_smul, abs_of_nonneg (pow_nonneg hu a)]
    calc
      _ ≤ ENNReal.ofReal (u ^ a) * (ENNReal.ofReal M * weightedVariation 1 (V a)) :=
        mul_le_mul' le_rfl (hO a ha' _ (hV a ha').1)
      _ = ENNReal.ofReal M * (ENNReal.ofReal (u ^ a) * weightedVariation 1 (V a)) := by ring
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hM]
        exact mul_le_mul' le_rfl (hV a ha').2
  refine (weightedVariation_sum 1 _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (K + 1))]
  push_cast
  ring_nf

/-- Substitution errors and the terminal replacement can both be collected
using the single variation bound on the output operators. -/
public theorem observationPolynomial_error {l : ℝ≥0∞} {m K N : ℕ} {u M E R : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (F : ℕ → (p a : ℕ) → PositionMeasures (p + 2 * a) →ₗ[ℝ] PositionMeasures p)
    (O : (a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (A : (a : ℕ) → PositionMeasures (m + 2 * a))
    (B : (p : ℕ) → PositionMeasures p) (ν : PositionMeasures m)
    (hO : ∀ a ≤ K, ∀ ρ : PositionMeasures (m + 2 * a), IsProjectedMeasure l ρ →
      weightedVariation 1 (O a ρ) ≤ ENNReal.ofReal M * weightedVariation 1 ρ)
    (hν : weightedVariation 1 (ν - ∑ a ∈ Finset.range (K + 1), u ^ a • O a (A a)) ≤ ENNReal.ofReal R)
    (hA : ∀ a ≤ K,
      let V := A a - expansionPolynomial (K - a) u
        (intervalCoefficient F B 0 N (m + 2 * a))
      IsProjectedMeasure l V ∧ ENNReal.ofReal (u ^ a) * weightedVariation 1 V ≤ ENNReal.ofReal E) :
    weightedVariation 1
      (ν - expansionPolynomial K u (observationPolynomialCoefficient F O B N)) ≤
        ENNReal.ofReal (R + (K + 1) * M * E) := by
  rw [expansionPolynomial_output]
  let V (a : ℕ) := A a - expansionPolynomial (K - a) u
    (intervalCoefficient F B 0 N (m + 2 * a))
  have he : ν - (∑ a ∈ Finset.range (K + 1), u ^ a • O a
      (expansionPolynomial (K - a) u (intervalCoefficient F B 0 N (m + 2 * a)))) =
    (ν - ∑ a ∈ Finset.range (K + 1), u ^ a • O a (A a)) +
      ∑ a ∈ Finset.range (K + 1), u ^ a • O a (V a) := by
    simp only [V, map_sub, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [he]
  refine (weightedVariation_add 1 _ _).trans ((add_le_add hν
    (weighted_output_sum_le hu hM O V hO hA)).trans_eq ?_)
  rw [← ENNReal.ofReal_add hR (by positivity)]

end KPZ.Expansion

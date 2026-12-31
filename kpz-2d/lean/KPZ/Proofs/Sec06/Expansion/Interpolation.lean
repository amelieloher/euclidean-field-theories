module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Foundations.WeakCoordinate.Interpolation

/-! Interval interpolation in total variation, Step 3 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

/-- Uniform control of a polynomial on a weak-coupling interval controls each
coefficient, with the appropriate inverse power of the interval length. -/
public theorem interpolation_variation (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℕ → PositionMeasures n) (h ε : ℝ), 0 < h → 0 ≤ ε →
      (∀ u ∈ Set.Ioc (0 : ℝ) h, weightedVariation 1 (expansionPolynomial K u a) ≤ ENNReal.ofReal ε) →
      ∀ j ≤ K, weightedVariation 1 (a j) ≤ ENNReal.ofReal (C * ε / h ^ j) := by
  let x (i : Fin (K + 1)) : ℝ := ((i : ℕ) + 1 : ℝ) / (K + 1)
  have hK : 0 < (K + 1 : ℝ) := by positivity
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have he := (div_left_inj' hK.ne').mp hij
    exact_mod_cast (add_right_cancel he)
  obtain ⟨B,C,hC,hB,hinter⟩ := Foundations.expansionCoefficientInterpolation K x hx
  refine ⟨C,hC,?_⟩
  intro n a h ε hh hε hbound j hj
  let j' : Fin (K+1) := ⟨j, by omega⟩
  have hx' (i : Fin (K+1)) : h * x i ∈ Set.Ioc (0 : ℝ) h := by
    have hp : 0 < x i := div_pos (by positivity) hK
    have hle : x i ≤ 1 := (div_le_one₀ hK).mpr (by
      have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.isLt
      exact add_le_add_left (by exact_mod_cast hi) _)
    exact ⟨mul_pos hh hp, mul_le_of_le_one_right hh.le hle⟩
  have he : h ^ j • a j = ∑ i, B j' i • expansionPolynomial K (h * x i) a :=
    hinter (PositionMeasures n) a h hh j'
  have hb : ENNReal.ofReal (h ^ j) * weightedVariation 1 (a j) ≤ ENNReal.ofReal (C * ε) := by
    rw [← abs_of_nonneg (pow_nonneg hh.le j), ← weightedVariation_smul, he]
    calc
      _ ≤ ∑ i, weightedVariation 1 (B j' i • expansionPolynomial K (h * x i) a) :=
        weightedVariation_sum 1 _ _
      _ ≤ ∑ i, ENNReal.ofReal (|B j' i| * ε) := by
        apply Finset.sum_le_sum
        intro i _
        rw [weightedVariation_smul, ENNReal.ofReal_mul (abs_nonneg _)]
        exact mul_le_mul' le_rfl (hbound _ (hx' i))
      _ = ENNReal.ofReal ((∑ i, |B j' i|) * ε) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) hε)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hB j') hε)
  have hpos : 0 < h ^ j := pow_pos hh j
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hpos.le, show h ^ j * (C * ε / h ^ j) = C * ε by
    field_simp [hpos.ne']]
  exact hb

end KPZ.Expansion

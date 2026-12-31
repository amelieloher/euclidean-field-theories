module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Foundations.TorusMeasures.VariationLimit
import Mathlib.Analysis.SpecificLimits.Normed

/-! Geometric convergence of signed-measure coefficients, Step 3 of the proof of Theorem 6.4. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Expansion

public theorem ordinaryVariation_mass {n : ℕ} (ν : PositionMeasures n) :
    weightedVariation 1 ν = ν.totalVariation Set.univ := by
  simp only [weightedVariation, Pi.one_apply, ENNReal.ofReal_one, lintegral_one]

private theorem ordinaryVariation_neg {n : ℕ} (ν : PositionMeasures n) :
    weightedVariation 1 (-ν) = weightedVariation 1 ν := by
  rw [← neg_one_smul ℝ ν, weightedVariation_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]

private theorem ordinaryVariation_sub_comm {n : ℕ} (ν ρ : PositionMeasures n) :
    weightedVariation 1 (ν - ρ) = weightedVariation 1 (ρ - ν) := by
  rw [← neg_sub, ordinaryVariation_neg]

/-- Summable successive differences in variation yield a measure and an
explicit geometric error bound, including the initial index. -/
public theorem coefficientLimit_geometric {n : ℕ} (P : ℕ → PositionMeasures n)
    {r C : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hC : 0 ≤ C) (N₀ : ℕ)
    (hP : ∀ N ≥ N₀, weightedVariation 1 (P (N + 1) - P N) ≤ ENNReal.ofReal (C * r ^ N)) :
    ∃ B : PositionMeasures n, (∀ N ≥ N₀,
      weightedVariation 1 (P N - B) ≤ ENNReal.ofReal (C * r ^ N / (1 - r))) ∧
      Tendsto (fun N => weightedVariation 1 (P N - B)) atTop (𝓝 0) := by
  let R (N : ℕ) := C * r ^ N / (1 - r)
  have hr' : 0 ≤ 1 - r := sub_nonneg.mpr hr₁.le
  have hR (N : ℕ) : 0 ≤ R N := div_nonneg (by positivity) hr'
  have hmono : Antitone R := by
    intro N L hNL
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr₁.le hNL) hC) hr'
  have he (N : ℕ) : C * r ^ N = R N - R (N + 1) := by
    dsimp only [R]
    rw [pow_succ]
    field_simp [sub_ne_zero.mpr hr₁.ne.symm]
  have htel (N : ℕ) (hN : N₀ ≤ N) (L : ℕ) :
      weightedVariation 1 (P (N + L) - P N) ≤ ENNReal.ofReal (R N - R (N + L)) := by
    induction L with
    | zero => simp only [Nat.add_zero, sub_self, weightedVariation_zero, ENNReal.ofReal_zero, le_refl]
    | succ L ih =>
      rw [show P (N + L.succ) - P N = (P (N + L + 1) - P (N + L)) + (P (N + L) - P N) by
        rw [show N + L.succ = N + L + 1 by omega]; abel]
      refine (weightedVariation_add 1 _ _).trans ((add_le_add (hP _ (by omega)) ih).trans_eq ?_)
      rw [he, ← ENNReal.ofReal_add (sub_nonneg.mpr (hmono (by omega)))
        (sub_nonneg.mpr (hmono (by omega)))]
      congr 1
      ring
  have hcauchy (p q : ℕ) (hp : N₀ ≤ p) (hpq : p ≤ q) :
      weightedVariation 1 (P p - P q) ≤ ENNReal.ofReal (R p) := by
    have hh := htel p hp (q - p)
    rw [Nat.add_sub_of_le hpq] at hh
    rw [ordinaryVariation_sub_comm]
    exact hh.trans (ENNReal.ofReal_le_ofReal (sub_le_self _ (hR _)))
  have htend : Tendsto R atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁
    simpa only [mul_zero, zero_div] using (h.const_mul C).div_const (1 - r)
  obtain ⟨B,hB⟩ := Foundations.signedMeasureVariationLimit _ P (fun ε hε => by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hε))
    refine ⟨max N N₀, fun p q hp hq => ?_⟩
    rw [← ordinaryVariation_mass]
    rcases le_total p q with hpq | hqp
    · exact (hcauchy p q ((le_max_right _ _).trans hp) hpq).trans
        (ENNReal.ofReal_le_ofReal (hN p ((le_max_left _ _).trans hp)).le)
    · rw [ordinaryVariation_sub_comm]
      exact (hcauchy q p ((le_max_right _ _).trans hq) hqp).trans
        (ENNReal.ofReal_le_ofReal (hN q ((le_max_left _ _).trans hq)).le))
  have hB' : Tendsto (fun N => weightedVariation 1 (P N - B)) atTop (𝓝 0) := by
    simpa only [ordinaryVariation_mass] using hB
  refine ⟨B, fun N hN => ?_, hB'⟩
  have hh : Tendsto (fun q => ENNReal.ofReal (R N) + weightedVariation 1 (P q - B))
      atTop (𝓝 (ENNReal.ofReal (R N))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hB'
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hh (eventually_atTop.2 ⟨N, fun q hq => ?_⟩)
  rw [show P N - B = (P N - P q) + (P q - B) by abel]
  exact (weightedVariation_add 1 _ _).trans (add_le_add_left (hcauchy N q hN hq) _)

end KPZ.Expansion

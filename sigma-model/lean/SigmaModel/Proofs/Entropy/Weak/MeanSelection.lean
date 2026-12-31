module

public import SigmaModel.Statements.Entropy.Moments

/-!
# Averaging the cost of exceptional anchors
P2:L5293–5297 and P2:L5424, for EntropyMeanTransport.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.EntropyWeak

/-- An affine bound by a nonnegative score with vanishing average gives an
eventual mean-cost bound. -/
theorem eventually_mean_cost_le (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (score : (j : ℕ) → Fin (N j) → ℝ) (hscore : ∀ j i, 0 ≤ score j i)
    (hs : Tendsto (fun j => (∑ i, score j i) / (N j : ℝ)) atTop (𝓝 0))
    (cost : (j : ℕ) → Fin (N j) → ℝ≥0∞) {e B : ℝ≥0∞}
    (he : 0 < e) (hB : B ≠ ∞)
    (hc : ∀ j i, cost j i ≤ e / 2 + B * ENNReal.ofReal (score j i)) :
    ∀ᶠ j in atTop, (∑ i, cost j i) / (N j : ℝ≥0∞) ≤ e := by
  have hhalf : 0 < e / 2 := ENNReal.div_pos he.ne' (by norm_num)
  have hlim : Tendsto (fun j => B * ENNReal.ofReal ((∑ i, score j i) / (N j : ℝ)))
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_const_mul hB).tendsto 0
    have h' := ENNReal.tendsto_ofReal hs
    simpa [Function.comp_def] using h.comp (by simpa using h')
  filter_upwards [hlim.eventually_lt_const hhalf] with j hj
  have hNj : (N j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hN j).ne'
  have hNjfin : (N j : ℝ≥0∞) ≠ ∞ := by simp
  calc
    _ ≤ (∑ i, (e / 2 + B * ENNReal.ofReal (score j i))) / (N j : ℝ≥0∞) := by
      gcongr
      exact hc j i
    _ = e / 2 + B * ENNReal.ofReal ((∑ i, score j i) / (N j : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hscore j i),
        ENNReal.add_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm (N j : ℝ≥0∞), ENNReal.mul_div_cancel_right hNj hNjfin,
        ENNReal.ofReal_div_of_pos (by exact_mod_cast hN j), ENNReal.ofReal_natCast]
      simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ e / 2 + e / 2 := add_le_add le_rfl hj.le
    _ = e := ENNReal.add_halves _

end SigmaModel.EntropyWeak

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Comparing the admissibility sizes before and after the step -/

open Real

namespace Phi44.Proofs

private theorem scale_sqrt_bound {a d g : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hg : 0 ≤ g)
    (h : (a / d)^2 * g ≤ 1) :
    a * sqrt g ≤ d := by
  have hs : (a / d * sqrt g)^2 ≤ 1 := by rw [mul_pow, sq_sqrt hg]; exact h
  have hp : 0 ≤ a / d * sqrt g := by positivity
  have hh : a / d * sqrt g ≤ 1 := by
    nlinarith only [hs, hp, sq_nonneg (a / d * sqrt g - 1)]
  rwa [div_mul_eq_mul_div, div_le_iff₀ hd, one_mul] at hh

/-- The order-two and order-five small-coupling thresholds and the two
sizes needed in Proposition 7.13 (paper lines 2107–2111). -/
public theorem stepCCont_compare_sizes {K ε₀ B₂ B₅ g g' : ℝ}
    (hK : 0 < K) (hε₀ : 0 < ε₀) (hB₂ : 0 ≤ B₂) (hB₅ : 0 ≤ B₅) (hg : 0 < g)
    (hlo : 9 / 10 * g ≤ g') (hhi : g' ≤ 2 * g)
    (h₂ : (B₂ / (9 / 10 * K))^2 * g ≤ 1)
    (h₅ : (B₅ / (9 / 10 * K)^3)^2 * g ≤ 1)
    (hε : 2 * (K / ε₀)^2 * g ≤ 1) :
    B₂ * sqrt g ≤ 9 / 10 * K ∧ B₅ * sqrt g ≤ (9 / 10 * K)^3 ∧
      K * sqrt g ≤ ε₀ ∧ 9 / 10 * (K * sqrt g) ≤ K * sqrt g' ∧ K * sqrt g' ≤ ε₀ := by
  have hg' : 0 ≤ g' := (by positivity : 0 ≤ 9 / 10 * g).trans hlo
  have hKε : K * sqrt (2 * g) ≤ ε₀ :=
    scale_sqrt_bound hK.le hε₀ (by positivity) (by linarith only [hε])
  have hi : K * sqrt g ≤ ε₀ :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith only [hg.le] : g ≤ 2 * g)) hK.le).trans hKε
  have hf : K * sqrt g' ≤ ε₀ := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hhi) hK.le).trans hKε
  have hr : 9 / 10 * (K * sqrt g) ≤ K * sqrt g' := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply (le_sqrt (by positivity) hg').2
    rw [mul_pow, sq_sqrt hg.le]
    nlinarith only [hlo, hg.le]
  exact ⟨scale_sqrt_bound hB₂ (by positivity) hg.le h₂,
    scale_sqrt_bound hB₅ (by positivity) hg.le h₅, hi, hr, hf⟩

end Phi44.Proofs

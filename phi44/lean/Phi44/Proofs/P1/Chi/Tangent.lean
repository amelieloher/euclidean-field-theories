module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the normalized mass derivatives

The tangent estimate compares every level with the endpoint of a stop.
Dividing two endpoint comparisons gives the tuned ratio (line 3000).
After the depth limit, the same estimate gives convergence of the normalized
derivatives and controls their ratio to level zero (line 3024).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Comparing two levels through their common endpoint costs at most twice
the sum of the two relative errors. -/
public theorem chi_intermediate_derivative_bound {z zi zk ei ek : ℝ}
    (hzi : 0 < zi) (hei : ei ≤ 1 / 2) (hek : ek ≤ 1 / 2)
    (hi : |z / zi - 1| ≤ ei) (hk : |z / zk - 1| ≤ ek) :
    0 < zk ∧ |zk - zi| ≤ 2 * (ei + ek) * zi := by
  have heₖ : 0 ≤ ek := (abs_nonneg _).trans hk
  have hposz : 0 < z := by
    have h₀ := (abs_le.mp hi).1
    by_contra! hz
    have hh := div_nonpos_of_nonpos_of_nonneg hz hzi.le
    linarith
  have hposq : 0 < z / zk := by linarith only [(abs_le.mp hk).1, hek]
  have hzk : 0 < zk := (div_pos_iff.mp hposq).resolve_right (fun h => hposz.not_gt h.1) |>.2
  have hiden : 1 / 2 ≤ z / zk := by linarith only [(abs_le.mp hk).1, hek]
  have hratio : zk / zi - 1 = ((z / zi - 1) - (z / zk - 1)) / (z / zk) := by
    field_simp [hzi.ne', hzk.ne', hposz.ne']
    ring
  have hb : |zk / zi - 1| ≤ 2 * (ei + ek) := by
    rw [hratio, abs_div, abs_of_pos hposq]
    calc
      _ ≤ (ei + ek) / (z / zk) := div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hi hk)) hposq.le
      _ ≤ (ei + ek) / (1 / 2) :=
        div_le_div_of_nonneg_left (add_nonneg ((abs_nonneg _).trans hi) heₖ) (by norm_num) hiden
      _ = _ := by ring
  refine ⟨hzk, ?_⟩
  have he : zk - zi = (zk / zi - 1) * zi := by field_simp [hzi.ne']
  rw [he, abs_mul, abs_of_pos hzi]
  exact mul_le_mul_of_nonneg_right hb hzi.le

/-- A uniform tail ratio implies convergence of the normalized derivatives.
The limiting ratio to the initial value obeys the same error bound. -/
public theorem chi_tuned_ratio_limit {z e : ℕ → ℝ} {a B : ℝ}
    (ha : 0 < a) (hlo : ∀ i, a ≤ z i) (hhi : ∀ i, z i ≤ B)
    (he : Tendsto e atTop (𝓝 0)) (hr : ∀ i k, i ≤ k → |z k - z i| ≤ e i * z i) :
    ∃ Z : ℝ, a ≤ Z ∧ Tendsto z atTop (𝓝 Z) ∧ ∀ i, |Z - z i| ≤ e i * z i := by
  have he₀ (i : ℕ) : 0 ≤ e i := by
    have hh := hr i i le_rfl
    rw [sub_self, abs_zero] at hh
    exact nonneg_of_mul_nonneg_left hh (ha.trans_le (hlo i))
  have hB := ha.trans_le ((hlo 0).trans (hhi 0))
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually_lt_const (div_pos hε hB))
    refine ⟨N, fun i hi k hk => ?_⟩
    wlog hik : i ≤ k generalizing i k
    · rw [dist_comm]
      exact this k hk i hi (le_of_not_ge hik)
    rw [Real.dist_eq, abs_sub_comm]
    exact ((hr i k hik).trans (mul_le_mul_of_nonneg_left (hhi i) (he₀ i))).trans_lt
      ((lt_div_iff₀ hB).mp (hN i hi))
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Z, le_of_tendsto_of_tendsto' tendsto_const_nhds hZ hlo, hZ, fun i => ?_⟩
  exact le_of_tendsto ((hZ.sub_const _).abs) ((eventually_ge_atTop i).mono fun k hk => hr i k hk)

end Phi44.Proofs

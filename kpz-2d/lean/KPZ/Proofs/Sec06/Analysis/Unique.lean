module

public import KPZ.Statements.Sec06.Analysis
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Uniqueness of the scalar expansion coefficients at fixed parameters. -/

open Filter
open scoped Topology

namespace KPZ

private theorem series_zero (k : ℕ) (u₀ D : ℝ) (hu₀ : 0 < u₀)
    (a : ℕ → ℝ)
    (h : ∀ u ∈ Set.Ioc (0 : ℝ) u₀,
      |∑ j ∈ Finset.range (k + 1), u ^ j * a j| ≤ D * u ^ (k + 1)) :
    a 0 = 0 := by
  have : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := inferInstance
  have hsmall : ∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0, u ∈ Set.Ioc (0 : ℝ) u₀ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu₀)] with u h₀ h₁
    exact ⟨h₀, h₁.le⟩
  have hc : Continuous (fun u : ℝ => |∑ j ∈ Finset.range (k + 1), u ^ j * a j|) := by
    fun_prop
  have hd : Continuous (fun u : ℝ => D * u ^ (k + 1)) := by fun_prop
  have hzero := tendsto_le_of_eventuallyLE hc.continuousWithinAt hd.continuousWithinAt
    (hsmall.mono fun u hu => h u hu)
  dsimp only at hzero
  rw [Finset.sum_range_succ'] at hzero
  simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero, pow_zero,
    one_mul, zero_add, mul_zero] at hzero
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

private theorem series_unique (k : ℕ) (u₀ D : ℝ) (hu₀ : 0 < u₀)
    (a : ℕ → ℝ)
    (h : ∀ u ∈ Set.Ioc (0 : ℝ) u₀,
      |∑ j ∈ Finset.range (k + 1), u ^ j * a j| ≤ D * u ^ (k + 1)) :
    ∀ j ≤ k, a j = 0 := by
  induction k generalizing a with
  | zero =>
    intro j hj
    simpa only [Nat.eq_zero_of_le_zero hj] using series_zero 0 u₀ D hu₀ a h
  | succ k ih =>
    intro j hj
    cases j with
    | zero => exact series_zero (k + 1) u₀ D hu₀ a h
    | succ j =>
      apply ih (fun i => a (i + 1)) ?_ j (Nat.le_of_succ_le_succ hj)
      intro u hu
      have hh := h u hu
      rw [Finset.sum_range_succ'] at hh
      simp only [series_zero (k + 1) u₀ D hu₀ a h, mul_zero, add_zero] at hh
      have he : (∑ i ∈ Finset.range (k + 1), u ^ (i + 1) * a (i + 1)) =
          u * ∑ i ∈ Finset.range (k + 1), u ^ i * a (i + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      rw [he, abs_mul, abs_of_pos hu.1, pow_succ] at hh
      exact le_of_mul_le_mul_left (by (convert hh using 1; ring)) hu.1

public theorem scalarExpansionCoefficientsUnique : ScalarExpansionCoefficientsUnique.Stmt := by
  intro k u₀ C hu₀ X A B h j hj
  apply sub_eq_zero.mp
  apply series_unique k u₀ (2 * C) hu₀ (fun i => A i - B i) ?_ j hj
  intro u hu
  simp only [mul_sub, Finset.sum_sub_distrib]
  change |expansionPolynomial k u A - expansionPolynomial k u B| ≤ _
  rw [show expansionPolynomial k u A - expansionPolynomial k u B =
    (X u - expansionPolynomial k u B) - (X u - expansionPolynomial k u A) by ring]
  exact (abs_sub _ _).trans (by linarith only [(h u hu).1, (h u hu).2])

end KPZ

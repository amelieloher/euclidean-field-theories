module

public import Phi44.Defs.S12.Setup
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-!
# Exponential tails control the fourth-power weight

The initial weighted estimate in Step 6 (paper line 4269) follows by
summing shells. Squaring the fourth power yields the eighth moment.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem shell_eighth_le {I : Type*} [Fintype I] (d : I → ℝ) (m : I → ℝ≥0∞)
    (A : ℝ≥0∞) (c : ℝ) (hc : 0 < c)
    (ht : ∀ n : ℕ, 1 ≤ n → (∑ i, if (n : ℝ) < d i then m i else 0) ≤ A * ENNReal.ofReal (Real.exp (-c * n))) :
    (∑ i, ENNReal.ofReal ((max (d i - 1) 0) ^ 8) * m i) ≤
      A * ENNReal.ofReal (∑' n : ℕ, (n : ℝ) ^ 8 * Real.exp (-c * n)) := by
  let f (i : I) (n : ℕ) := ENNReal.ofReal ((n : ℝ) ^ 8) * (if (n : ℝ) < d i then m i else 0)
  have he (i : I) : ENNReal.ofReal ((max (d i - 1) 0) ^ 8) * m i ≤ ∑' n, f i n := by
    by_cases h : d i ≤ 1
    · simp [max_eq_right (sub_nonpos.mpr h)]
    let n := ⌈d i⌉₊ - 1
    have hd : 1 < d i := lt_of_not_ge h
    have hn : 1 + n = ⌈d i⌉₊ := by
      have hh : 1 < ⌈d i⌉₊ := Nat.lt_ceil.mpr (by simpa using hd)
      dsimp [n]
      omega
    have hn₁ : (n : ℝ) < d i := by
      apply Nat.lt_ceil.mp
      omega
    have hn₂ : max (d i - 1) 0 ≤ (n : ℝ) := by
      have hceil := Nat.le_ceil (d i)
      rw [← hn, Nat.cast_add, Nat.cast_one] at hceil
      exact max_le (by linarith only [hceil]) (Nat.cast_nonneg _)
    refine le_trans ?_ (ENNReal.le_tsum (f := f i) n)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) hn₂ 8))
      (by simp only [ite_eq_left hn₁]; exact le_rfl)
  calc
    _ ≤ ∑ i, ∑' n, f i n := Finset.sum_le_sum fun i _ => he i
    _ = ∑' n, ∑ i, f i n := by simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := f))
    _ ≤ ∑' n : ℕ, A * ENNReal.ofReal ((n : ℝ) ^ 8 * Real.exp (-c * n)) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      by_cases hn : n = 0
      · subst n
        simp [f]
      · simp only [f, ← Finset.mul_sum, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg n) _)]
        have hh := mul_le_mul' (le_rfl (a := ENNReal.ofReal ((n : ℝ) ^ 8))) (ht n (Nat.pos_of_ne_zero hn))
        exact hh.trans_eq (by ac_rfl)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (Real.summable_pow_mul_exp_neg_nat_mul 8 hc)]

/-- Applying (e.local) on each integer shell bounds the initial polynomial
weight by a constant depending only on the exponential rate. -/
public theorem weighted_hessian_le {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (U : TorusField N → TorusSite N → TorusSite N → ℂ)
    (hU : ∀ x y, MemLp (fun φ => U φ x y) 2 μ) {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (A : ℝ≥0∞)
    (h : ∀ n : ℕ, 1 ≤ n → farNormSq μ U (n * R) ≤ A * ENNReal.ofReal (Real.exp (-c * n))) :
    sqNormField μ (fun φ (p : TorusSite N × TorusSite N) =>
      ((max (torusDist p.1 p.2 / R - 1) 0) ^ 4 : ℝ) * U φ p.1 p.2) ≤
      A * ENNReal.ofReal (∑' n : ℕ, (n : ℝ) ^ 8 * Real.exp (-c * n)) := by
  classical
  let d (p : TorusSite N × TorusSite N) := torusDist p.1 p.2 / R
  let m (p : TorusSite N × TorusSite N) := sqNorm μ (fun φ => U φ p.1 p.2)
  have ht (n : ℕ) (hn : 1 ≤ n) :
      ∑ p, (if (n : ℝ) < d p then m p else 0) ≤ A * ENNReal.ofReal (Real.exp (-c * n)) := by
    rw [Fintype.sum_prod_type]
    simpa only [d, m, farNormSq, sqNorm, lt_div_iff₀ hR] using h n hn
  have hw (p : TorusSite N × TorusSite N) (φ : TorusField N) :
      ‖((max (d p - 1) 0) ^ 4 : ℝ) * U φ p.1 p.2‖ₑ ^ 2 =
        ENNReal.ofReal ((max (d p - 1) 0) ^ 8) * ‖U φ p.1 p.2‖ₑ ^ 2 := by
    rw [enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) _),
      ← ENNReal.ofReal_pow (pow_nonneg (le_max_right _ _) _), ← pow_mul]
  change (∫⁻ φ, ∑ p, ‖((max (d p - 1) 0) ^ 4 : ℝ) * U φ p.1 p.2‖ₑ ^ 2 ∂μ) ≤ _
  simp_rw [hw]
  have hM (p : TorusSite N × TorusSite N) : AEMeasurable (fun φ => ‖U φ p.1 p.2‖ₑ ^ 2) μ :=
    (hU p.1 p.2).aemeasurable.enorm.pow_const _
  have hm (p : TorusSite N × TorusSite N) :
      AEMeasurable (fun φ => ENNReal.ofReal (max (d p - 1) 0 ^ 8) * ‖U φ p.1 p.2‖ₑ ^ 2) μ :=
    aemeasurable_const.mul (hM p)
  rw [lintegral_finsetSum' _ (fun p _ => hm p)]
  simp_rw [lintegral_const_mul'' _ (hM _)]
  exact shell_eighth_le d m A c hc ht

end Phi44.Proofs.Average

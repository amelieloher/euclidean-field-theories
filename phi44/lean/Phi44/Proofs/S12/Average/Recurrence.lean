module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Scalar recurrences in the averaged-gradient estimate

The finite-sum estimate is used after the normalization at paper line 4288.
-/

namespace Phi44.Proofs.Average

/-- The discrete integral inequality in Step 6, with a bound on the sum of
the nonnegative coefficients. -/
public theorem weighted_gronwall (u a : ℕ → ℝ) (A S : ℝ) (hA : 0 ≤ A)
    (ha : ∀ k, 0 ≤ a k) (j : ℕ)
    (hu : ∀ n ≤ j, u n ≤ A + ∑ k ∈ Finset.range n, a k * (1 + u k))
    (hS : ∑ k ∈ Finset.range j, a k ≤ S) :
    ∀ n ≤ j, 1 + u n ≤ (1 + A) * Real.exp S := by
  let v (n : ℕ) := 1 + A + ∑ k ∈ Finset.range n, a k * (1 + u k)
  have hv (n : ℕ) (hn : n ≤ j) : 1 + u n ≤ v n := by
    dsimp [v]
    rw [add_assoc]
    exact add_le_add_right (hu n hn) 1
  have hstep (n : ℕ) (hn : n ≤ j) : v (n + 1) ≤ (1 + a n) * v n := by
    change 1 + A + (∑ k ∈ Finset.range (n + 1), a k * (1 + u k)) ≤ _
    rw [Finset.sum_range_succ, ← add_assoc]
    change v n + a n * (1 + u n) ≤ _
    calc
      _ ≤ v n + a n * v n := add_le_add_right (mul_le_mul_of_nonneg_left (hv n hn) (ha n)) _
      _ = _ := by ring
  have hbound (n : ℕ) (hn : n ≤ j) : v n ≤ (1 + A) * Real.exp (∑ k ∈ Finset.range n, a k) := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      have hn' := Nat.le_of_succ_le hn
      calc
        _ ≤ (1 + a n) * v n := hstep n hn'
        _ ≤ (1 + a n) * ((1 + A) * Real.exp (∑ k ∈ Finset.range n, a k)) :=
          mul_le_mul_of_nonneg_left (ih hn') (add_nonneg zero_le_one (ha n))
        _ ≤ Real.exp (a n) * ((1 + A) * Real.exp (∑ k ∈ Finset.range n, a k)) := by
          exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _)
            (mul_nonneg (add_nonneg zero_le_one hA) (Real.exp_pos _).le)
        _ = _ := by rw [Finset.sum_range_succ, Real.exp_add]; ring
  intro n hn
  have hsum : ∑ k ∈ Finset.range n, a k ≤ ∑ k ∈ Finset.range j, a k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ => ha k
  exact (hv n hn).trans ((hbound n hn).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum.trans hS)) (add_nonneg zero_le_one hA)))

/-- The sum of the gradient increments in Step 1, applied pointwise. -/
public theorem sum_range_gradient_increment {E : Type*} [AddCommGroup E]
    (G : ℕ → E) (X : E) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), (match j with
      | 0 => G 0 - X
      | k + 1 => G (k + 1) - G k)) = G i - X := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    change G i - X + (G (i + 1) - G i) = G (i + 1) - X
    abel

private theorem reversed_geometric_sum (q : ℝ) (hq : 0 ≤ q) (hq₁ : q < 1) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), q ^ (i - j)) ≤ (1 - q)⁻¹ := by
  have h := Finset.sum_range_reflect (fun j => q ^ j) (i + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  rw [geom_sum_eq hq₁.ne]
  calc
    _ = (1 - q ^ (i + 1)) / (1 - q) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    _ ≤ 1 / (1 - q) :=
      div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq _)) (sub_nonneg.mpr hq₁.le)
    _ = _ := one_div _

private theorem scale_sizes (p : ℝ) (hp : 0 ≤ p) (δ : ℕ → ℝ) (m : ℕ)
    (hδ : ∀ j < m, δ j ≤ p * δ (j + 1)) (j i : ℕ) (hji : j ≤ i) (hi : i ≤ m) :
    δ j ≤ p ^ (i - j) * δ i := by
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i hj ih =>
    have hlt : i < m := hi
    calc
      _ ≤ p ^ (i - j) * δ i := ih hlt.le
      _ ≤ p ^ (i - j) * (p * δ (i + 1)) := mul_le_mul_of_nonneg_left (hδ i hlt) (pow_nonneg hp _)
      _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.succ_sub hj]

/-- Summing the decay from each individual scale costs a finite geometric
factor uniform in both observed levels, as in Step 8 (line 4295). -/
public theorem sum_increment_rates {b κ : ℝ} (hb : 1 < b) (hκ : 0 < κ)
    (δ : ℕ → ℝ) (m i n : ℕ) (hi : i ≤ m)
    (hδ : ∀ j < m, δ j ≤ b ^ κ * δ (j + 1)) (hiδ : 0 ≤ δ i) :
    (∑ j ∈ Finset.range (i + 1), δ j * b ^ (-(4 * κ * ((n : ℝ) - j)))) ≤
      (1 - b ^ (-3 * κ))⁻¹ * (δ i * b ^ (-(4 * κ * ((n : ℝ) - i)))) := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hq : 0 < b ^ (-3 * κ) := Real.rpow_pos_of_pos hb₀ _
  have hq₁ : b ^ (-3 * κ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have hpow (j : ℕ) (hj : j ≤ i) :
      (b ^ κ) ^ (i - j) * b ^ (-(4 * κ * ((n : ℝ) - j))) =
        (b ^ (-3 * κ)) ^ (i - j) * b ^ (-(4 * κ * ((n : ℝ) - i))) := by
    rw [← Real.rpow_mul_natCast hb₀.le, ← Real.rpow_mul_natCast hb₀.le,
      ← Real.rpow_add hb₀, ← Real.rpow_add hb₀, Nat.cast_sub hj]
    congr 1
    ring
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (b ^ (-3 * κ)) ^ (i - j) * (δ i * b ^ (-(4 * κ * ((n : ℝ) - i)))) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        _ ≤ ((b ^ κ) ^ (i - j) * δ i) * b ^ (-(4 * κ * ((n : ℝ) - j))) :=
          mul_le_mul_of_nonneg_right (scale_sizes _ (Real.rpow_nonneg hb₀.le _) δ m hδ j i hj' hi)
            (Real.rpow_nonneg hb₀.le _)
        _ = _ := by
          rw [mul_right_comm, hpow j hj', mul_assoc, mul_comm (b ^ (-(4 * κ * ((n : ℝ) - i))))]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (reversed_geometric_sum _ hq.le hq₁ i)
        (mul_nonneg hiδ (Real.rpow_nonneg hb₀.le _))

end Phi44.Proofs.Average

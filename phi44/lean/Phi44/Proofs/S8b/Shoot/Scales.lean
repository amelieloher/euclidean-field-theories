module

public import Phi44.Defs.S8b.Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! Uniform running sums for the running coupling and the geometric
allowance in paper lines 2312–2317. -/

namespace Phi44.Proofs

open Finset

/-- The comparison scale (u_m) is positive and decreasing. -/
public theorem shooting_couplingScale_pos {g : ℝ} (hg : 0 < g) (m : ℕ) :
    0 < couplingScale g m :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Nat.cast_nonneg _))

public theorem shooting_couplingScale_antitone {g : ℝ} (hg : 0 < g) :
    Antitone (couplingScale g) := by
  intro i j hij
  unfold couplingScale
  exact inv_anti₀ (add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Nat.cast_nonneg _))
    (add_le_add_right (by exact_mod_cast hij) _)

public theorem shooting_couplingScale_zero (g : ℝ) : couplingScale g 0 = g := by
  simp [couplingScale]

private theorem shooting_couplingScale_square_step {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (k : ℕ) : couplingScale g k ^ 2 ≤ 2 * (couplingScale g k - couplingScale g (k + 1)) := by
  let u := couplingScale g k
  let a := g⁻¹ + (k : ℝ)
  have ha : 0 < a := inv_pos.mp (shooting_couplingScale_pos hg k)
  have hu : u ≤ 1 := ((shooting_couplingScale_antitone hg) (Nat.zero_le k)).trans
    ((shooting_couplingScale_zero g).le.trans hg₁)
  have he : u - couplingScale g (k + 1) = u ^ 2 / (1 + u) := by
    change a⁻¹ - (g⁻¹ + ((k + 1 : ℕ) : ℝ))⁻¹ = a⁻¹ ^ 2 / (1 + a⁻¹)
    push_cast
    rw [← add_assoc]
    change a⁻¹ - (a + 1)⁻¹ = a⁻¹ ^ 2 / (1 + a⁻¹)
    have h₁ : 0 < a + 1 := by positivity
    have h₂ : 0 < 1 + a⁻¹ := by positivity
    field_simp [ha.ne', h₁.ne', h₂.ne']
    ring
  change u ^ 2 ≤ _
  rw [he, ← mul_div_assoc]
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (shooting_couplingScale_pos hg k).le)).2
  nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu)]

/-- The sum of the squared comparison scales is bounded by the initial
coupling, independently of the stopping level. -/
public theorem shooting_couplingScale_sq_sum {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (j : ℕ) :
    (∑ k ∈ range j, couplingScale g k ^ 2) ≤ 2 * g := by
  calc
    _ ≤ ∑ k ∈ range j, 2 * (couplingScale g k - couplingScale g (k + 1)) :=
      sum_le_sum fun k _ => shooting_couplingScale_square_step hg hg₁ k
    _ = 2 * (g - couplingScale g j) := by
      rw [← mul_sum, sum_range_sub', shooting_couplingScale_zero]
    _ ≤ _ := by linarith only [shooting_couplingScale_pos hg j]

private theorem shooting_geom_sum {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (j : ℕ) :
    (∑ k ∈ range j, r ^ k) ≤ (1 - r)⁻¹ := by
  have hn : r ≠ 1 := hr₁.ne
  have hpos : 0 < 1 - r := sub_pos.mpr hr₁
  rw [geom_sum_eq hn]
  rw [show (r ^ j - 1) / (r - 1) = (1 - r ^ j) / (1 - r) by
    rw [← neg_div_neg_eq]; congr 1 <;> ring]
  rw [← one_div (1 - r)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) hpos.le

/-- A geometric series read backward from a stopping level has the
same uniform bound as the forward geometric series. -/
public theorem shooting_backward_geom_sum {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {i j : ℕ}
    (hj : j ≤ i + 1) : (∑ k ∈ range j, r ^ (i - k)) ≤ (1 - r)⁻¹ := by
  rw [← sum_range_reflect]
  refine (sum_le_sum (g := fun k => r ^ k) fun k hk => ?_).trans
    (shooting_geom_sum hr.le hr₁ j)
  have hki := mem_range.mp hk
  exact pow_le_pow_of_le_one hr.le hr₁.le (by omega)

/-- The coefficient errors at the fine and stop ends have a bound
independent of the depth. -/
public theorem shooting_coef_decay_sum {b d : ℝ} (hb : 1 < b) (hd : 0 < d)
    {n j : ℕ} (hj : j ≤ n) :
    (∑ k ∈ range j, ((b ^ k) ^ (-d) + ((b ^ k) / (b ^ n)) ^ d)) ≤
      2 * (1 - b ^ (-d))⁻¹ := by
  let q := b ^ (-d)
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hq : 0 < q := Real.rpow_pos_of_pos hb₀ _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hd)
  have he (k : ℕ) (hk : k < j) : (b ^ k) ^ (-d) + ((b ^ k) / (b ^ n)) ^ d = q ^ k + q ^ (n - k) := by
    have hkn := hk.le.trans hj
    have he' : b ^ n = b ^ k * b ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    have hdiv : b ^ k / b ^ n = (b ^ (n - k))⁻¹ := by
      rw [he', div_mul_eq_div_div, div_self (pow_ne_zero _ hb₀.ne'), one_div]
    rw [hdiv, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul hb₀.le,
      ← Real.rpow_natCast_mul hb₀.le, mul_comm (k : ℝ), mul_comm ((n - k : ℕ) : ℝ),
      Real.rpow_mul_natCast hb₀.le, Real.rpow_mul_natCast hb₀.le]
  rw [sum_congr rfl fun k hk => he k (mem_range.mp hk), sum_add_distrib, two_mul]
  exact add_le_add (shooting_geom_sum hq.le hq₁ j)
    (shooting_backward_geom_sum hq hq₁ (hj.trans (Nat.le_succ n)))

end Phi44.Proofs

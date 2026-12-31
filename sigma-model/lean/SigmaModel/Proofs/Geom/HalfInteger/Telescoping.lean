module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Ring

/-! Two-sided telescoping for P2:L3968. -/

public section

open Filter Topology

namespace SigmaModel.HalfInteger

private theorem nat_difference (g : ℕ → ℝ)
    (hs : Summable (fun n => g n - g (n + 1)))
    (ht : Tendsto g atTop (𝓝 0)) :
    HasSum (fun n => g n - g (n + 1)) (g 0) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs.norm).2
  simp_rw [Finset.sum_range_sub']
  simpa using tendsto_const_nhds.sub ht

private theorem pos_difference (g : ℤ → ℝ)
    (hs : Summable (fun n : ℤ => g n - g (n + 1)))
    (hp : Tendsto (fun n : ℕ => g n) atTop (𝓝 0)) :
    HasSum (fun n : ℕ => g n - g ((n : ℤ) + 1)) (g 0) := by
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  have hp' := hs.comp_injective hi
  have h : Summable (fun n : ℕ => g n - g (↑(n + 1) : ℤ)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hp'
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
    nat_difference (fun n : ℕ => g n) h hp

private theorem neg_difference (g : ℤ → ℝ)
    (hs : Summable (fun n : ℤ => g n - g (n + 1)))
    (hm : Tendsto (fun n : ℕ => g (- (n : ℤ))) atTop (𝓝 0)) :
    HasSum (fun n : ℕ => g (-((n : ℤ) + 1)) - g (-((n : ℤ) + 1) + 1)) (-g 0) := by
  have hj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
    intro a b hab
    change -((a : ℤ) + 1) = -((b : ℤ) + 1) at hab
    omega
  have hm' := hs.comp_injective hj
  have he (n : ℕ) : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
  have h : Summable (fun n : ℕ => -g (- (n : ℤ)) - -g (- (↑(n + 1) : ℤ))) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, he, neg_sub_neg] using hm'
  have ht : Tendsto (fun n : ℕ => -g (- (n : ℤ))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hm.neg
  simpa only [Nat.cast_zero, neg_zero, Nat.cast_add, Nat.cast_one, he, neg_sub_neg] using
    nat_difference (fun n : ℕ => -g (- (n : ℤ))) h ht

/-- A summable discrete difference has zero sum if its primitive vanishes at both ends. -/
theorem tsum_sub_succ_eq_zero (g : ℤ → ℝ)
    (hs : Summable (fun n => g n - g (n + 1)))
    (hp : Tendsto (fun n : ℕ => g n) atTop (𝓝 0))
    (hm : Tendsto (fun n : ℕ => g (- (n : ℤ))) atTop (𝓝 0)) :
    (∑' n : ℤ, (g n - g (n + 1))) = 0 := by
  have h : HasSum (fun n : ℤ => g n - g (n + 1)) (g 0 + -g 0) :=
    HasSum.of_nat_of_neg_add_one (pos_difference g hs hp) (neg_difference g hs hm)
  rw [h.tsum_eq, add_neg_cancel]

end SigmaModel.HalfInteger

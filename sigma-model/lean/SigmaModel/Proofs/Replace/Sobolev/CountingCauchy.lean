module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.FiniteSupport.Basic

/-! Counting Cauchy–Schwarz for finite support, P2:L1353. -/

public section

namespace SigmaModel.DiscreteSobolev

open Function

theorem counting_cauchy {ι : Type*} (a b : ι → ℝ)
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b)
    (han : ∀ i, 0 ≤ a i) (hbn : ∀ i, 0 ≤ b i) :
    (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  classical
  let s := ha.toFinset ∪ hb.toFinset
  have haz (i : ι) (hi : i ∉ s) : a i = 0 := by
    by_contra h
    apply hi
    exact Finset.mem_union_left _ (ha.mem_toFinset.mpr h)
  have hbz (i : ι) (hi : i ∉ s) : b i = 0 := by
    by_contra h
    apply hi
    exact Finset.mem_union_right _ (hb.mem_toFinset.mpr h)
  rw [tsum_eq_sum (s := s) (fun i hi => by rw [haz i hi, zero_mul]),
    tsum_eq_sum (s := s) (fun i hi => by rw [haz i hi]; norm_num),
    tsum_eq_sum (s := s) (fun i hi => by rw [hbz i hi]; norm_num)]
  simpa only [Real.sqrt_sq (han _), Real.sqrt_sq (hbn _)] using
    (Real.sum_sqrt_mul_sqrt_le (f := fun i => a i^2) (g := fun i => b i^2)
      s (fun _ => sq_nonneg _) (fun _ => sq_nonneg _))

end SigmaModel.DiscreteSobolev

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# p.local: limits of double sequences with summable increments

The coefficients `f_{m,j} = lim_i P_{i,2j}(0)` (12:321-325): if `|u_{m,i+1} - u_{m,i}| ≤ b_i` with `b`
summable, then `u_{m,·}` converges, the limit differs from `u_{m,i}` by the tail of `b`, and the limits
converge as `m → ∞` when every `u_{·,i}` does (the convergence in `i` is uniform in `m`).
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.LocalExp

/-- The limit in `i` of a sequence with summable increments, its distance to the terms, and the
convergence of the limits in `m`. -/
theorem limit_of_increments (u : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (hb : Summable b)
    (hu : ∀ m i, |u m (i + 1) - u m i| ≤ b i)
    (hl : ∀ i, ∃ L, Tendsto (fun m => u m i) atTop (𝓝 L)) :
    (∀ m, Tendsto (u m) atTop (𝓝 (limUnder atTop (u m)))) ∧
    (∀ m i, |limUnder atTop (u m) - u m i| ≤ ∑' k, b (i + k)) ∧
    ∃ L, Tendsto (fun m => limUnder atTop (u m)) atTop (𝓝 L) := by
  have hd : ∀ m i, dist (u m i) (u m i.succ) ≤ b i := fun m i => by
    rw [Real.dist_eq, abs_sub_comm]; exact hu m i
  have hconv : ∀ m, Tendsto (u m) atTop (𝓝 (limUnder atTop (u m))) := fun m =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable b (hd m) hb))
  have htail : ∀ m i, |limUnder atTop (u m) - u m i| ≤ ∑' k, b (i + k) := fun m i => by
    have := dist_le_tsum_of_dist_le_of_tendsto b (hd m) hb (hconv m) i
    rwa [Real.dist_eq, abs_sub_comm] at this
  refine ⟨hconv, htail, ?_⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro η hη
  have ht : Tendsto (fun i => ∑' k, b (k + i)) atTop (𝓝 0) := tendsto_sum_nat_add b
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))).exists
  obtain ⟨L, hL⟩ := hl i
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq (η / 3) (by positivity)
  refine ⟨M, fun m hm m' hm' => ?_⟩
  have h1 := htail m i
  have h2 := htail m' i
  have h3 := hM m hm m' hm'
  have e : ∑' k, b (i + k) = ∑' k, b (k + i) := by simp_rw [add_comm i]
  rw [e] at h1 h2
  rw [Real.dist_eq] at h3 ⊢
  calc |limUnder atTop (u m) - limUnder atTop (u m')|
      ≤ |limUnder atTop (u m) - u m i| + |u m i - u m' i| + |u m' i - limUnder atTop (u m')| := by
        have := abs_sub_le (limUnder atTop (u m)) (u m i) (limUnder atTop (u m'))
        have := abs_sub_le (u m i) (u m' i) (limUnder atTop (u m'))
        linarith
    _ < η / 3 + η / 3 + η / 3 := by
        rw [abs_sub_comm (u m' i)]
        have := h1.trans_lt hi
        have := h2.trans_lt hi
        linarith
    _ = η := by ring

/-- `(1 + i)^k e^{-ci}` is summable for `c > 0`. -/
theorem summable_pow_exp (k : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Summable fun i : ℕ => C * (1 + (i : ℝ)) ^ k * Real.exp (-(c * i)) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul k hc
  have h1 : Summable fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ k * Real.exp (-c * ((i + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).2 h
  have h2 := h1.mul_left (C * Real.exp c)
  refine h2.congr fun i => ?_
  push_cast
  have : Real.exp (-c * ((i : ℝ) + 1)) = Real.exp (-(c * i)) * (Real.exp c)⁻¹ := by
    rw [← Real.exp_neg c, ← Real.exp_add]; ring_nf
  rw [this]
  field_simp
  ring

end YMFlow.M2.Proofs.LocalExp

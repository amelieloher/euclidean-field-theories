module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform Poisson-series truncation, P2:L6434

A common time window controls every sequence with absolute values at most one.
-/

public section

namespace SigmaModel.RelaxBondLatticeLimit

open Filter Real
open scoped Topology

/-- Absolute tail of a Poisson-series majorant, uniformly in bounded coefficients. -/
theorem poisson_tail {T ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ a : ℕ → ℝ, (∀ j, |a j| ≤ 1) →
      |(∑' j : ℕ, (4 * t) ^ j / (j.factorial : ℝ) * a j) -
        ∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) * a j| ≤ ε := by
  let b (j : ℕ) := (4 * T) ^ j / (j.factorial : ℝ)
  have hb : Summable b := Real.summable_pow_div_factorial _
  have htail : Tendsto (fun N => ∑' j : ℕ, b (j + N)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' j, b j) (f := atTop)).sub
      hb.hasSum.tendsto_sum_nat
    rw [sub_self] at h
    convert h using 1
    funext N
    linarith [hb.sum_add_tsum_nat_add N]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp htail).2 ε hε)
  refine ⟨N, ?_⟩
  intro t ht a ha
  have ht0 : 0 ≤ t := ht.1
  let f (j : ℕ) := (4 * t) ^ j / (j.factorial : ℝ) * a j
  have hbound (j : ℕ) : |f j| ≤ b j := by
    rw [show f j = (4 * t) ^ j / (j.factorial : ℝ) * a j from rfl, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (4 * t) ^ j / (j.factorial : ℝ))]
    calc
      _ ≤ (4 * t) ^ j / (j.factorial : ℝ) := mul_le_of_le_one_right (by positivity) (ha j)
      _ ≤ b j := by unfold b; gcongr; exact ht.2
  have hf : Summable f := hb.of_norm_bounded (by simpa [Real.norm_eq_abs] using hbound)
  have htail' : Summable (fun j => b (j + N)) := (summable_nat_add_iff N).2 hb
  have hfabs : Summable (fun j => ‖f (j + N)‖) :=
    htail'.of_norm_bounded (fun j => by simpa [Real.norm_eq_abs] using hbound (j + N))
  change |(∑' j, f j) - ∑ j ∈ Finset.range N, f j| ≤ ε
  rw [← hf.sum_add_tsum_nat_add N, add_sub_cancel_left]
  exact ((norm_tsum_le_tsum_norm hfabs).trans
    (hfabs.tsum_le_tsum (by simpa [Real.norm_eq_abs] using fun j => hbound (j + N)) htail')).trans
      (hN N le_rfl).le

end SigmaModel.RelaxBondLatticeLimit

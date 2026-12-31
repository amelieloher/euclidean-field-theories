module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact

/-!
# Scale selection for the rare-event estimate

The cutoff radius is fixed by the first block length above the
logarithmic threshold in paper line 5202.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.ColField

public theorem cutoff_scale {b : ℕ} (M : ℕ) {q : ℝ} (hq : 1 < q)
    (hM : q ≤ (b : ℝ) ^ M) :
    ∃ m ≤ M, q ≤ (b : ℝ) ^ m ∧ (b : ℝ) ^ m ≤ (b : ℝ) * q := by
  let h : ∃ n : ℕ, q ≤ (b : ℝ) ^ n := ⟨M, hM⟩
  let m := Nat.find h
  have hm : q ≤ (b : ℝ) ^ m := Nat.find_spec h
  refine ⟨m, Nat.find_min' h hM, hm, ?_⟩
  cases hcase : m with
  | zero =>
    rw [hcase, pow_zero] at hm
    exact (not_le_of_gt hq hm).elim
  | succ n =>
    have hh : ¬ q ≤ (b : ℝ) ^ n := Nat.find_min h (show n < m by rw [hcase]; omega)
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hh)) (Nat.cast_nonneg _)

public theorem log_absorption :
    ∃ H > (0 : ℝ), ∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      (1 + |Real.log γ|) ^ 6 * Real.sqrt (Real.sqrt γ) ≤ H * γ ^ (1 / 5 : ℝ) := by
  let f (t : ℝ) := (1 + t) ^ 6 * Real.exp (-t / 20)
  have hc : Continuous f := by fun_prop
  have ht : Tendsto f atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
      (tendsto_atTop_add_const_left _ (1 / 20) (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 20)))
    have hh' := hh.const_mul ((20 : ℝ) ^ 6 * Real.exp (1 / 20))
    rw [mul_zero] at hh'
    convert hh' using 1
    ext t
    change f t = 20 ^ 6 * Real.exp (1 / 20) * ((1 / 20 + 1 / 20 * t) ^ 6 * Real.exp (-(1 / 20 + 1 / 20 * t)))
    rw [show -(1 / 20 + 1 / 20 * t : ℝ) = -t / 20 - 1 / 20 by ring, Real.exp_sub]
    rw [show (1 / 20 + 1 / 20 * t : ℝ) = (1 + t) / 20 by ring]
    dsimp only [f]
    field_simp
  obtain ⟨r, hr⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (show (Set.Icc (0 : ℝ) (max 0 r)).Nonempty from
    ⟨0, le_rfl, le_max_left _ _⟩) hc.continuousOn
  let H := max 1 (f x)
  refine ⟨H, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro γ hγ
  let t := -Real.log γ
  have ht₀ : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hγ.1.le hγ.2)
  have hlog : |Real.log γ| = t := abs_of_nonpos (neg_nonneg.mp ht₀)
  have hbound : f t ≤ H := by
    by_cases h : t ≤ max 0 r
    · exact (hx ⟨ht₀, h⟩).trans (le_max_right _ _)
    · exact (hr t ((le_max_right 0 r).trans (le_of_not_ge h))).le.trans (le_max_left _ _)
  have hγ' : γ = Real.exp (-t) := by rw [show -t = Real.log γ by simp [t], Real.exp_log hγ.1]
  rw [hlog, hγ', Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.exp_nonneg _)]
  rw [← Real.exp_mul, ← Real.exp_mul,
    show -t * ((1 / 2 : ℝ) * (1 / 2)) = -t / 20 + -t * (1 / 5) by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)

end Phi44.Proofs.ColField

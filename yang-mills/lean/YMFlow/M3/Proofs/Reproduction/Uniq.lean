module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Polynomial
public import YMFlow.Lib.Misc.RU1

/-!
# Uniqueness of asymptotic expansions

A polynomial `Σ_{k ≤ n} a_k s^k` which is `O(s^{n+1})` as `s → 0+` vanishes; in the variable `β = s⁻¹`,
`Σ_{h < 4} β^{1-h} d_h = O(β^{-3})` forces `d = 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace YMFlow.M3.Proofs.Reproduction

/-- **Uniqueness of expansions in powers of `β`**: `|Σ_{h<4} β^{1-h} d_h| ≤ Cβ^{-3}` for large `β` forces
`d = 0`. -/
theorem beta_coeffs_zero (d : Fin 4 → ℝ) (C β₀ : ℝ)
    (h : ∀ β : ℝ, β₀ ≤ β → |∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * d i| ≤ C * β ^ (-3 : ℝ)) :
    ∀ i, d i = 0 := by
  set s₀ : ℝ := (max β₀ 1)⁻¹ with hs₀
  have hs₀p : 0 < s₀ := inv_pos.2 (lt_max_of_lt_right one_pos)
  have key := YMFlow.Lib.Misc.coeffs_zero_of_bound 3 (fun k => if hk : k < 4 then d ⟨k, hk⟩ else 0) C s₀ hs₀p
    (fun s hs hs' => ?_)
  · intro i
    have := key i (by omega)
    simpa using this
  have hβ : β₀ ≤ s⁻¹ := by
    have : max β₀ 1 ≤ s⁻¹ := by
      rw [hs₀] at hs'
      exact (le_inv_comm₀ hs (lt_max_of_lt_right one_pos)).1 hs'
    exact (le_max_left _ _).trans this
  have hb := h s⁻¹ hβ
  have hsp : 0 < s⁻¹ := inv_pos.2 hs
  have e1 : ∑ i : Fin 4, s⁻¹ ^ ((1 : ℝ) - (i : ℕ)) * d i =
      s⁻¹ * ∑ k ∈ range (3 + 1), (fun k => if hk : k < 4 then d ⟨k, hk⟩ else 0) k * s ^ k := by
    simp only [YMFlow.Lib.Misc.rpow_one_sub_nat hsp, inv_inv]
    rw [Fin.sum_univ_four, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      dite_true, show (2 : ℕ) < 4 by norm_num, show (3 : ℕ) < 4 by norm_num, show (0 : ℕ) < 4 by norm_num,
      show (1 : ℕ) < 4 by norm_num, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring
  have e2 : s⁻¹ ^ (-3 : ℝ) = s ^ 3 := by
    rw [Real.rpow_neg hsp.le, Real.inv_rpow hs.le, inv_inv, show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [e1, e2, abs_mul, abs_of_pos hsp] at hb
  have := mul_le_mul_of_nonneg_left hb hs.le
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  calc _ ≤ s * (C * s ^ 3) := this
    _ = C * s ^ (3 + 1) := by ring

end YMFlow.M3.Proofs.Reproduction

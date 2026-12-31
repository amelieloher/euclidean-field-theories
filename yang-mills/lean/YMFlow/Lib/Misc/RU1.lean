module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Polynomial

/-!
# YMFlow.Lib.Misc.RU1

Library subject `Misc`: uniqueness of asymptotic expansions. Shared declarations
and the proof declarations they need, copied here unchanged except for their names
(`coeff_zero_of_bound` was private in its source). Sources (M3):

- `YMFlow.M3.Proofs.Reproduction.Uniq` (`coeff_zero_of_bound`, `coeffs_zero_of_bound`, `rpow_one_sub_nat`)
- `YMFlow.M3.Proofs.Reproduction.Compare` (`beta_coeffs_zero3`)
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace YMFlow.Lib.Misc

/-- The constant term of a polynomial which is `O(s^{n+1})` near `0+` vanishes. -/
theorem coeff_zero_of_bound (n : ℕ) (a : ℕ → ℝ) (C s₀ : ℝ) (hs₀ : 0 < s₀)
    (h : ∀ s : ℝ, 0 < s → s ≤ s₀ → |∑ k ∈ range (n + 1), a k * s ^ k| ≤ C * s ^ (n + 1)) :
    a 0 = 0 := by
  have hP : Tendsto (fun s : ℝ => |∑ k ∈ range (n + 1), a k * s ^ k|) (𝓝[>] 0)
      (𝓝 |∑ k ∈ range (n + 1), a k * (0 : ℝ) ^ k|) := by
    have hc : Continuous fun s : ℝ => |∑ k ∈ range (n + 1), a k * s ^ k| := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hQ : Tendsto (fun s : ℝ => C * s ^ (n + 1)) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ (n + 1))) := by
    have hc : Continuous fun s : ℝ => C * s ^ (n + 1) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), |∑ k ∈ range (n + 1), a k * s ^ k| ≤ C * s ^ (n + 1) := by
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs using h s hs.1 hs.2.le
  have hle := le_of_tendsto_of_tendsto hP hQ hev
  rw [sum_range_succ'] at hle
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero,
    sum_const_zero, pow_zero, mul_one, zero_add] at hle
  exact abs_nonpos_iff.1 hle


/-- **Uniqueness of expansions in powers of `s`.** -/
theorem coeffs_zero_of_bound : ∀ (n : ℕ) (a : ℕ → ℝ) (C s₀ : ℝ), 0 < s₀ →
    (∀ s : ℝ, 0 < s → s ≤ s₀ → |∑ k ∈ range (n + 1), a k * s ^ k| ≤ C * s ^ (n + 1)) →
    ∀ k, k ≤ n → a k = 0
  | 0, a, C, s₀, hs₀, h, k, hk => by
    rw [Nat.le_zero.1 hk]; exact coeff_zero_of_bound 0 a C s₀ hs₀ h
  | n + 1, a, C, s₀, hs₀, h, k, hk => by
    have h0 := coeff_zero_of_bound (n + 1) a C s₀ hs₀ h
    have h' : ∀ s : ℝ, 0 < s → s ≤ s₀ →
        |∑ k ∈ range (n + 1), a (k + 1) * s ^ k| ≤ C * s ^ (n + 1) := by
      intro s hs hs'
      have hb := h s hs hs'
      rw [sum_range_succ', h0, zero_mul, add_zero] at hb
      have e : ∑ k ∈ range (n + 1), a (k + 1) * s ^ (k + 1) =
          s * ∑ k ∈ range (n + 1), a (k + 1) * s ^ k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      rw [e, abs_mul, abs_of_pos hs, pow_succ, mul_comm (s ^ (n + 1)) s, ← mul_assoc,
        mul_comm C s, mul_assoc] at hb
      exact le_of_mul_le_mul_left hb hs
    rcases k with _ | k
    · exact h0
    · exact coeffs_zero_of_bound n (fun k => a (k + 1)) C s₀ hs₀ h' k (by omega)


/-- `β^{1-h} = β · (β⁻¹)^h` for `β > 0`. -/
theorem rpow_one_sub_nat {β : ℝ} (hβ : 0 < β) (h : ℕ) :
    β ^ ((1 : ℝ) - h) = β * β⁻¹ ^ h := by
  rw [Real.rpow_sub hβ, Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]


/-- `|Σ_{h<4} β^{1-h} d_h| ≤ Cβ^{-2}` for large `β` forces `d_0 = d_1 = d_2 = 0`. -/
theorem beta_coeffs_zero3 (d : Fin 4 → ℝ) (C β₀ : ℝ)
    (h : ∀ β : ℝ, β₀ ≤ β → |∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * d i| ≤ C * β ^ (-2 : ℝ)) :
    ∀ i : Fin 4, (i : ℕ) ≤ 2 → d i = 0 := by
  set s₀ : ℝ := (max β₀ 1)⁻¹ with hs₀
  have hs₀p : 0 < s₀ := inv_pos.2 (lt_max_of_lt_right one_pos)
  have key := coeffs_zero_of_bound 2 (fun k => if hk : k < 4 then d ⟨k, hk⟩ else 0) (C + |d 3|) s₀ hs₀p
    (fun s hs hs' => ?_)
  · intro i hi
    have := key i hi
    simpa using this
  have hβ : β₀ ≤ s⁻¹ := by
    have : max β₀ 1 ≤ s⁻¹ := by
      rw [hs₀] at hs'
      exact (le_inv_comm₀ hs (lt_max_of_lt_right one_pos)).1 hs'
    exact (le_max_left _ _).trans this
  have hs1 : s ≤ 1 := by
    have : 1 ≤ s⁻¹ := (le_max_right β₀ 1).trans ((le_inv_comm₀ hs (lt_max_of_lt_right one_pos)).1 hs')
    exact (one_le_inv₀ hs).1 this
  have hb := h s⁻¹ hβ
  have hsp : 0 < s⁻¹ := inv_pos.2 hs
  have e1 : ∑ i : Fin 4, s⁻¹ ^ ((1 : ℝ) - (i : ℕ)) * d i =
      s⁻¹ * (∑ k ∈ range (2 + 1), (fun k => if hk : k < 4 then d ⟨k, hk⟩ else 0) k * s ^ k + d 3 * s ^ 3) := by
    simp only [rpow_one_sub_nat hsp, inv_inv]
    rw [Fin.sum_univ_four, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      dite_true, show (2 : ℕ) < 4 by norm_num, show (0 : ℕ) < 4 by norm_num,
      show (1 : ℕ) < 4 by norm_num, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring
  have e2 : s⁻¹ ^ (-2 : ℝ) = s ^ 2 := by
    rw [Real.rpow_neg hsp.le, Real.inv_rpow hs.le, inv_inv, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [e1, e2, abs_mul, abs_of_pos hsp] at hb
  have h3 := mul_le_mul_of_nonneg_left hb hs.le
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h3
  set S := ∑ k ∈ range (2 + 1), (fun k => if hk : k < 4 then d ⟨k, hk⟩ else 0) k * s ^ k
  have h4 : |d 3 * s ^ 3| ≤ |d 3| * s ^ (2 + 1) := by rw [abs_mul, abs_of_pos (pow_pos hs 3)]
  calc |S| = |(S + d 3 * s ^ 3) - d 3 * s ^ 3| := by ring_nf
    _ ≤ |S + d 3 * s ^ 3| + |d 3 * s ^ 3| := abs_sub _ _
    _ ≤ s * (C * s ^ 2) + |d 3| * s ^ (2 + 1) := add_le_add h3 h4
    _ = (C + |d 3|) * s ^ (2 + 1) := by ring


end YMFlow.Lib.Misc

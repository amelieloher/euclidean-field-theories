module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Dyadic chaining for one path

If a path `b` on `[0,∞)` starts at zero and its increments over the intervals of the `n`-th dyadic grid of `[0,T]` are at most `E n`, then `|b| ≤ ∑ₙ E n` on the grids, and by
continuity on `[0,T]`. Ported from the formalization of the four-dimensional model, `Phi44/Proofs/P1/DynExist/Chaining.lean`. Background for `paper/phi44eps.tex`, line 5703.
-/

public section

open Filter Topology
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.DynWeight

variable {b : ℝ≥0 → ℝ} {T : ℝ≥0} {E : ℕ → ℝ≥0∞}

private theorem abs_grid_le (hb0 : b 0 = 0)
    (h : ∀ n k : ℕ, k < 2 ^ n → ENNReal.ofReal |b ((k + 1) * T / 2 ^ n) - b (k * T / 2 ^ n)| ≤ E n) :
    ∀ N k : ℕ, k ≤ 2 ^ N → ENNReal.ofReal |b (k * T / 2 ^ N)| ≤ ∑ n ∈ Finset.range (N + 1), E n := by
  intro N
  induction N with
  | zero =>
    intro k hk
    rw [pow_zero] at hk
    interval_cases k
    · simp [hb0]
    · simpa [hb0] using h 0 0 (by norm_num)
  | succ N ih =>
    intro k hk
    rw [Finset.sum_range_succ _ (N + 1)]
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
    · have hjN : j ≤ 2 ^ N := by rw [pow_succ] at hk; omega
      have he : (k : ℝ≥0) * T / 2 ^ (N + 1) = j * T / 2 ^ N := by
        rw [hj, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
        field_simp
      rw [he]
      exact (ih j hjN).trans le_self_add
    · have hjN : j ≤ 2 ^ N := by rw [pow_succ] at hk; omega
      have h2 : ((2 * j : ℕ) : ℝ≥0) * T / 2 ^ (N + 1) = j * T / 2 ^ N := by
        rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
        field_simp
      have hinc := h (N + 1) (2 * j) (by rw [pow_succ]; omega)
      rw [h2] at hinc
      have hk' : (k : ℝ≥0) * T / 2 ^ (N + 1) = ((2 * j : ℕ) + 1) * T / 2 ^ (N + 1) := by rw [hj, Nat.cast_add, Nat.cast_one]
      rw [hk']
      refine le_trans ?_ (add_le_add (ih j hjN) hinc)
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [abs_sub_abs_le_abs_sub (b (((2 * j : ℕ) + 1) * T / 2 ^ (N + 1))) (b (j * T / 2 ^ N))]

/-- **Chaining.** -/
theorem abs_le_tsum (hb0 : b 0 = 0) (hc : Continuous b)
    (h : ∀ n k : ℕ, k < 2 ^ n → ENNReal.ofReal |b ((k + 1) * T / 2 ^ n) - b (k * T / 2 ^ n)| ≤ E n)
    {s : ℝ≥0} (hs : s ≤ T) : ENNReal.ofReal |b s| ≤ ∑' n, E n := by
  rcases eq_zero_or_pos T with hT | hT
  · rw [le_antisymm (hs.trans hT.le) zero_le, hb0, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hpow (N : ℕ) : (0 : ℝ≥0) < 2 ^ N := by positivity
  set k : ℕ → ℕ := fun N => ⌊s * 2 ^ N / T⌋₊
  have hkle (N : ℕ) : (k N : ℝ≥0) * T / 2 ^ N ≤ s := by
    rw [div_le_iff₀ (hpow N), ← le_div_iff₀ hT]
    exact Nat.floor_le zero_le
  have hklt (N : ℕ) : s ≤ (k N : ℝ≥0) * T / 2 ^ N + T / 2 ^ N := by
    have h1 : s * 2 ^ N / T < (k N : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hT] at h1
    rw [← add_div, le_div_iff₀ (hpow N)]
    exact h1.le.trans_eq (by ring)
  have hk2 (N : ℕ) : k N ≤ 2 ^ N := by
    have h2 : s * 2 ^ N / T ≤ 2 ^ N := by
      rw [div_le_iff₀ hT, mul_comm]
      exact mul_le_mul_right hs _
    have h3 : (k N : ℝ≥0) ≤ 2 ^ N := (Nat.floor_le zero_le).trans h2
    exact_mod_cast h3
  have h0 : Tendsto (fun N : ℕ => (T : ℝ) / 2 ^ N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (T : ℝ)
  have hconv : Tendsto (fun N => (k N : ℝ≥0) * T / 2 ^ N) atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N => (s : ℝ) - T / 2 ^ N) (h := fun _ => (s : ℝ)) ?_
      tendsto_const_nhds (fun N => ?_) (fun N => NNReal.coe_le_coe.2 (hkle N))
    · simpa using (tendsto_const_nhds (x := (s : ℝ))).sub h0
    · have h1 : (s : ℝ) ≤ ((k N : ℝ≥0) * T / 2 ^ N : ℝ≥0) + T / 2 ^ N := by exact_mod_cast hklt N
      dsimp only
      linarith
  refine le_of_tendsto' (ENNReal.tendsto_ofReal ((hc.tendsto s).comp hconv).abs) fun N => ?_
  exact (abs_grid_le hb0 h N (k N) (hk2 N)).trans (ENNReal.sum_le_tsum _)

end Phi44Eps.Proofs.DynWeight

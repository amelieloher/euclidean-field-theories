module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterating the half-contraction at fixed terminal level (paper lines 3668–3670). -/

namespace Phi44.Proofs

/-- The factor from comparing the reciprocal coupling scales is summable
against the half-contraction. -/
public theorem qdiff_polynomial_le_geometric (n : ℕ) :
    (1 + (n : ℝ)) ^ 3 ≤ 512 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (3 / 2 : ℝ), Nat.cast_succ]
    by_cases hn : n < 7
    · have hsmall : (n : ℝ) + 2 ≤ 8 := by exact_mod_cast (show n + 2 ≤ 8 by omega)
      have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc
        _ = ((n : ℝ) + 2) ^ 3 := by ring
        _ ≤ 8 ^ 3 := pow_le_pow_left₀ (by positivity) hsmall 3
        _ ≤ 512 * ((3 / 2 : ℝ) ^ n * (3 / 2 : ℝ)) := by nlinarith only [hp]
    · have hn' : (7 : ℝ) ≤ n := by exact_mod_cast (show 7 ≤ n by omega)
      have hratio : (n : ℝ) + 2 ≤ (9 / 8 : ℝ) * (1 + n) := by linarith
      calc
        _ = ((n : ℝ) + 2) ^ 3 := by ring
        _ ≤ ((9 / 8 : ℝ) * (1 + n)) ^ 3 := pow_le_pow_left₀ (by positivity) hratio 3
        _ = (9 / 8 : ℝ) ^ 3 * (1 + (n : ℝ)) ^ 3 := mul_pow ..
        _ ≤ (3 / 2 : ℝ) * (1 + (n : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ _ := by
          exact (mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 3 / 2 by norm_num)).trans_eq (by ring)

/-- A bound for the iteration with a decaying initial condition and a
geometrically amplified source term. -/
public theorem qdiff_half_iteration {u : ℕ → ℝ} {a E : ℝ} (hE : 0 ≤ E)
    {i : ℕ} (hi : 1 ≤ i) (hbase : u 1 ≤ a)
    (hstep : ∀ k, 1 ≤ k → k < i →
      u (k + 1) ≤ (1 / 2 : ℝ) * u k + E * (3 / 2 : ℝ) ^ (i - k)) :
    u i ≤ (1 / 2 : ℝ) ^ (i - 1) * a + 6 * E := by
  have h (k : ℕ) (hk : k + 1 ≤ i) :
      u (k + 1) ≤ (1 / 2 : ℝ) ^ k * a + 6 * E * (3 / 2 : ℝ) ^ (i - (k + 1)) := by
    induction k with
    | zero =>
      simp only [zero_add, pow_zero, one_mul]
      exact hbase.trans (le_add_of_nonneg_right (by positivity))
    | succ k ih =>
      have hki : k + 1 < i := by omega
      have hh := ih hki.le
      have hr := hstep (k + 1) (by omega) hki
      have hp : i - (k + 1) = i - (k + 1 + 1) + 1 := by omega
      rw [hp, pow_succ (3 / 2 : ℝ)] at hh hr
      rw [pow_succ (1 / 2 : ℝ)]
      have hcalc := add_le_add (mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 1 / 2 by norm_num))
        (le_refl (E * ((3 / 2 : ℝ) ^ (i - (k + 1 + 1)) * (3 / 2))))
      exact hr.trans (hcalc.trans_eq (by ring))
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] using h k le_rfl

end Phi44.Proofs

module

public import KPZ.Statements.Sec05.Interval
import Mathlib.Tactic.Linarith

/-!
# Successive cutoff choices

The recursion implements the choice in Step 3 of the proof of Proposition 5.15.
-/

open scoped ENNReal

namespace KPZ.Interval

/-- Each cutoff absorbs the loss of the preceding trial test. -/
public theorem chooseCutoffs (σ : ℕ → ℝ) (hσ : ∀ j, 0 < σ j) :
    ∃ α : ℕ → ℝ, 3 ≤ α 0 ∧ StrictMono α ∧
      ∀ j, (if j = 0 then 0 else 2 * α (j - 1) + 1) + 1 ≤ σ j * α j := by
  let α : ℕ → ℝ := Nat.rec (max 3 (1 / σ 0))
    (fun j a => max (a + 1) ((2 * a + 2) / σ (j + 1)))
  refine ⟨α, le_max_left .., strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro j
    exact (lt_add_one (α j)).trans_le (le_max_left ..)
  · intro j
    cases j with
    | zero =>
      simp only [ite_true, zero_add]
      rw [mul_comm (σ 0), ← div_le_iff₀ (hσ 0)]
      exact le_max_right ..
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, mul_comm (σ (j + 1)), ← div_le_iff₀ (hσ (j + 1))]
      exact le_max_right ..

/-- The cutoffs lie within the multiplier comparison range. -/
public theorem cutoff_le {α : ℕ → ℝ} (hα : 3 ≤ α 0) (hm : StrictMono α) {M : ℕ}
    (hM : 1 ≤ M) (j : ℕ) : trialCutoff α M j ≤ 1 / 8 := by
  have ha := hα.trans (hm.monotone (Nat.zero_le j))
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have he : (3 : ℝ) ≤ α j * M := by
    exact ha.trans (le_mul_of_one_le_right (by linarith) hM')
  unfold trialCutoff
  have hb : (8 : ℝ) ≤ Real.exp 3 := by
    have hh := Real.add_one_le_exp (1 : ℝ)
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    calc
      (8 : ℝ) = (2 * 2 * 2) := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by gcongr <;> linarith
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  exact hb.trans (Real.exp_le_exp.mpr he)

/-- The comparison rate absorbs the exponential loss with one exponential to spare. -/
public theorem cutoff_absorb {a A σ M : ℝ} (hM : 0 ≤ M) (h : A + 1 ≤ σ * a) :
    Real.exp (A * M) * (Real.exp (-(a * M))) ^ σ ≤ Real.exp (-M) := by
  rw [← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right h hM
  linarith only [show A * M + M ≤ σ * a * M by simpa only [add_mul, one_mul] using hh,
    show -(a * M) * σ = -(σ * a * M) by ring]

end KPZ.Interval

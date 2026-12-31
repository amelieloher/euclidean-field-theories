module

public import SigmaModel.Statements.Cost.Budget
public import SigmaModel.Proofs.Cost.Budget.SeriesTools

/-! The geometric sum of the copied lift differences, L4915. -/

public section

namespace SigmaModel

theorem CostLabelLiftSeries.proof : CostLabelLiftSeries.Stmt := by
  intro ρ a c hρ hρ' ha hc
  let f (j : ℕ) := ρ ^ j * (1 + c * ((j : ℝ) + 1)) ^ a
  have hf := CostBudget.summable_geometric_affine_rpow hρ hρ' hc ha
  have hn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hsum : 0 ≤ ∑' j, f j := tsum_nonneg hn
  refine ⟨1 + ∑' j, f j, by linarith, ?_⟩
  intro k B hB hcomp
  apply add_le_add_right
  calc
    _ ≤ ∑ l ∈ Finset.range k, f (k - 1 - l) := by
      apply Finset.sum_le_sum
      intro l hl
      have hlk := Finset.mem_range.mp hl
      have hb : 0 < B k := by linarith
      have hbl : B k ≤ B l := (hcomp l hlk.le).1
      have hd : (k - l : ℕ) = k - 1 - l + 1 := by omega
      have hr : B l / B k ≤ 1 + c * (((k - 1 - l : ℕ) : ℝ) + 1) := by
        rw [div_le_iff₀ hb]
        have h := (hcomp l hlk.le).2
        rw [hd, Nat.cast_add, Nat.cast_one] at h
        nlinarith [mul_nonneg (mul_nonneg hc (show 0 ≤
          (((k - 1 - l : ℕ) : ℝ) + 1) by positivity)) (show 0 ≤ B k - 1 by linarith)]
      have he : k - l - 1 = k - 1 - l := by omega
      dsimp [f]
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith) hb.le) hr ha) (by positivity)
    _ = ∑ l ∈ Finset.range k, f l := Finset.sum_range_reflect f k
    _ ≤ ∑' j, f j := hf.sum_le_tsum _ (fun j _ => hn j)

end SigmaModel

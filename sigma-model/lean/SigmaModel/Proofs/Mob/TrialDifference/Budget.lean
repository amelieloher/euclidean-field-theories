module

public import SigmaModel.Proofs.Cost.LabelOne.Scales
public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore

/-! Summation of the stiffness-weighted profile losses (L5546–L5549). -/

public section

namespace SigmaModel.MobTrialDifference

open Real

/-- The stiffness ratio at every finer level is at most linear in its lag
from the fine trial level. -/
theorem lag_ratio {n L k l : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hl : l ≤ k)
    {β b Bl Bk C : ℝ} (hb : 1 ≤ b) (hbK : b ≤ Bk) (hC : 0 ≤ C)
    (hBk : Bk ≤ C * b)
    (hk : IsRemaining n β ((L : ℝ) ^ k) Bk)
    (hrem : IsRemaining n β ((L : ℝ) ^ l) Bl) :
    Bl / b ≤ (C + ((n : ℝ) - 2) * log L / (2 * π - 1)) *
      (1 + ((k-l : ℕ) : ℝ)) := by
  let d := ((n : ℝ) - 2) * log L / (2 * π - 1)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hd : 0 ≤ d := by
    dsimp [d]
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL'))
      (by linarith [Real.pi_gt_three])
  have hh := CostLabelOne.strength_growth hn hL (hb.trans hbK) hl hk hrem
  change Bl ≤ Bk + d * (k-l : ℕ) at hh
  have hlag : 0 ≤ ((k-l : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ (zero_lt_one.trans_le hb)).mpr
  calc
    Bl ≤ C * b + d * (k-l : ℕ) := by linarith
    _ ≤ C * b + d * (k-l : ℕ) * b := by
      linarith [le_mul_of_one_le_right (mul_nonneg hd hlag) hb]
    _ ≤ (C + d) * (1 + ((k-l : ℕ) : ℝ)) * b := by
      have hh : C + d * (k-l : ℕ) ≤ (C + d) * (1 + (k-l : ℕ)) := by
        nlinarith [mul_nonneg hC hlag]
      nlinarith [mul_le_mul_of_nonneg_right hh (zero_lt_one.trans_le hb).le]

/-- A uniform geometric sum absorbs the linear stiffness loss. -/
theorem budget_sum {L k : ℕ} (hL : 2 ≤ L) {C₁ C G r b : ℝ}
    (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) (hG : 0 ≤ G) (hr : 0 < r) (hb : 1 ≤ b)
    (hgeom : ∑ l ∈ Finset.range k, (L : ℝ) ^ l * (1 + ((k-l : ℕ) : ℝ)) ≤
      G * (L : ℝ) ^ k)
    (hsize : 0 < k → (L : ℝ) ^ k ≤ r / b ^ 2)
    (D : ℕ → ℝ)
    (hD : ∀ l < k, D l ≤ 4 * C₁ * (L : ℝ) ^ (l+1) / r *
      (C * (1 + ((k-l : ℕ) : ℝ)))) :
    ∑ l ∈ Finset.range k, D l ≤ (4 * C₁ * L * C * G) * b ^ (-2 : ℝ) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ b), Real.rpow_two]
  by_cases hk : k = 0
  · subst k
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let K := 4 * C₁ * L * C / r
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ ∑ l ∈ Finset.range k, K * ((L : ℝ) ^ l * (1 + ((k-l : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro l hl
      refine (hD l (Finset.mem_range.mp hl)).trans_eq ?_
      dsimp [K]
      rw [pow_succ]
      ring
    _ = K * ∑ l ∈ Finset.range k, (L : ℝ) ^ l * (1 + ((k-l : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ K * (G * (r / b ^ 2)) :=
      mul_le_mul_of_nonneg_left (hgeom.trans
        (mul_le_mul_of_nonneg_left (hsize (Nat.pos_of_ne_zero hk)) hG)) hK
    _ = _ := by dsimp [K]; field_simp

end SigmaModel.MobTrialDifference

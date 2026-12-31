module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import Mathlib.Analysis.PSeries

/-! # Summation of inverse powers of the remaining stiffness (L7568–L7571). -/

public section

namespace SigmaModel.PointReturn

open SpinPredictionBounds

/-- A uniform inverse-power sum over the prefix, from the linear spacing of stiffness. -/
theorem error_sum (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (i : ℕ) (B : ℕ → ℝ),
      1 ≤ B i → (∀ k ≤ i, IsRemaining n β ((L : ℝ)^k) (B k)) →
      ∀ M : ℝ, 0 ≤ M → ∑ k : Fin i, B k ^ (-(M+2)) ≤ C * B i ^ (-M) := by
  let γ := stiffGamma n L
  have hγ : 0 < γ := gamma_pos hn hL
  let f (k : ℕ) : ℝ := (γ * (k+1 : ℕ))⁻¹ ^ 2
  have hf : Summable f := by
    have hs := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have hs' := (summable_nat_add_iff 1).2 hs
    have h := hs'.mul_left (γ⁻¹^2)
    refine h.congr fun k => ?_
    simp [f, mul_pow, mul_inv_rev]
    ring
  have hfn (k : ℕ) : 0 ≤ f k := sq_nonneg _
  have hsum : 0 ≤ ∑' k, f k := tsum_nonneg hfn
  refine ⟨1+∑' k, f k, by linarith, ?_⟩
  intro β i B hB hrem M hM
  have hBi : 0 < B i := by linarith
  have hterm (k : Fin i) : B k ^ (-(M+2)) ≤ B i ^ (-M) * f (i-1-k.val) := by
    have hgap := (remaining_spacing hn hL (hrem k k.isLt.le) (hrem i le_rfl)
      k.isLt.le hB).1
    have hBk : B i ≤ B k := remaining_anti hn hL (hrem k k.isLt.le) (hrem i le_rfl)
      k.isLt.le
    have hBk0 := hBi.trans_le hBk
    rw [show -(M+2) = -M + -(2:ℝ) by ring, Real.rpow_add hBk0,
      Real.rpow_neg hBk0.le (2:ℝ), Real.rpow_two]
    have hm := Real.rpow_le_rpow_of_nonpos hBi hBk (by linarith : -M ≤ 0)
    have hd : γ * ((i-1-k.val+1 : ℕ) : ℝ) ≤ B k := by
      rw [show i-1-k.val+1 = i-k.val by omega]
      linarith
    have hd0 : 0 < γ * ((i-1-k.val+1 : ℕ) : ℝ) := by positivity
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (γ * ((i-1-k.val+1 : ℕ) : ℝ))) hd 2
    have hinv : (B k ^ 2)⁻¹ ≤ f (i-1-k.val) := by
      dsimp [f]
      simpa only [inv_pow] using (inv_anti₀ (by positivity) hpow)
    gcongr
  calc
    _ ≤ ∑ k : Fin i, B i ^ (-M) * f (i-1-k.val) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = B i ^ (-M) * ∑ k ∈ Finset.range i, f k := by
      rw [← Finset.mul_sum, ← Finset.sum_range_reflect]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun k => f (i-1-k)) i)
    _ ≤ _ := by
      rw [mul_comm (1+∑' k, f k)]
      exact mul_le_mul_of_nonneg_left
        ((hf.sum_le_tsum _ (fun k _ => hfn k)).trans (le_add_of_nonneg_left zero_le_one))
        (Real.rpow_nonneg hBi.le _)

/-- A larger desired trace stiffness is still on the grid at any earlier retained level. -/
theorem grid_of_remaining {n L k : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H β B : ℝ}
    (hH : 1 ≤ H) (hB : H ≤ B) (hrem : IsRemaining n β ((L : ℝ)^k) B) :
    H ≤ β ∧ k ≤ gridTop n L H β := by
  have hβ := hB.trans (hrem.le hn)
  refine ⟨hβ, ?_⟩
  have hL' : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hbranch : (2 * Real.pi)⁻¹ ≤ H := by
    have hi := inv_lt_one_of_one_lt₀ (show 1 < 2 * Real.pi by linarith [Real.pi_gt_three])
    linarith
  have hΦ := (logLength_strictMonoOn hn).monotoneOn hbranch (hbranch.trans hB) hB
  have he := hrem.2.2.2
  rw [Real.log_pow] at he
  apply Nat.le_floor
  exact (le_div_iff₀ (Real.log_pos hL')).mpr (by linarith)

end SigmaModel.PointReturn

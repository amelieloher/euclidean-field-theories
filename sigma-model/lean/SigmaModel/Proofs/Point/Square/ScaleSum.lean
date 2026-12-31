module

public import SigmaModel.Statements.Point.Prediction
import SigmaModel.Proofs.Cost.Budget.SeriesTools

/-! PointPredictionScaleSum, L7646–L7654: a polynomially weighted geometric sum. -/

public section

namespace SigmaModel

open Real

private theorem pointScaleTerm {L : ℕ} (hL : 2 ≤ L) {ν D : ℝ}
    (hν : 0 ≤ ν) (hD : 0 ≤ D) {i j : ℕ} (hij : i ≤ j)
    {b B N₁ N₂ : ℝ} (hB : 1 ≤ B) (hb : B ≤ b)
    (hub : b ≤ B + D * (j - i : ℕ)) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂) :
    (b / B) ^ ν * ((L : ℝ) ^ i / b.sqrt) * min N₁ ((L : ℝ) ^ i * N₂) ≤
      ((L : ℝ)⁻¹ ^ (j - i) * (1 + D * ((j - i : ℕ) + 1)) ^ ν) *
        ((L : ℝ) ^ j / B.sqrt * min N₁ ((L : ℝ) ^ j * N₂)) := by
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : 0 < (L : ℝ) := by linarith
  have hBpos : 0 < B := by linarith
  have hbpos : 0 < b := hBpos.trans_le hb
  have hpow : (L : ℝ) ^ i ≤ (L : ℝ) ^ j := pow_le_pow_right₀ hL' hij
  have hratio : b / B ≤ 1 + D * ((j - i : ℕ) + 1) := by
    apply (div_le_iff₀ hBpos).2
    have h := mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg hD (Nat.cast_nonneg (j-i)))
    nlinarith only [hub, h, mul_nonneg hD hBpos.le]
  have heq : (L : ℝ)⁻¹ ^ (j - i) * (L : ℝ) ^ j = (L : ℝ) ^ i := by
    conv_lhs => rw [show j = i + (j - i) by omega, Nat.add_sub_cancel_left, pow_add]
    rw [inv_pow]
    field_simp
  calc
    _ ≤ (1 + D * ((j - i : ℕ) + 1)) ^ ν * ((L : ℝ) ^ i / B.sqrt) *
        min N₁ ((L : ℝ) ^ j * N₂) := by
      gcongr
    _ = _ := by rw [← heq]; ring

theorem PointPredictionScaleSum.proof : PointPredictionScaleSum.Stmt := by
  intro L hL ν D hν hD
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  let f : ℕ → ℝ := fun m => (L : ℝ)⁻¹ ^ m * (1 + D * ((m : ℝ) + 1)) ^ ν
  have hf : Summable f := CostBudget.summable_geometric_affine_rpow
    (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hL') hD hν
  have hf₀ (m : ℕ) : 0 ≤ f m := by dsimp [f]; positivity
  have hsum : 0 ≤ ∑' m, f m := tsum_nonneg hf₀
  refine ⟨1 + ∑' m, f m, by linarith, ?_⟩
  intro j B hB hBj N₁ N₂ h₁ h₂
  let K := (L : ℝ) ^ j / (B j).sqrt * min N₁ ((L : ℝ) ^ j * N₂)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range j, f (j - i) * K := by
      apply Finset.sum_le_sum
      intro i hi
      have hij := Finset.mem_range.mp hi
      exact pointScaleTerm hL hν hD hij.le hB (hBj i hij).1 (hBj i hij).2 h₁ h₂
    _ = (∑ i ∈ Finset.range j, f (j - i)) * K := by rw [Finset.sum_mul]
    _ ≤ (∑' m, f m) * K := by
      apply mul_le_mul_of_nonneg_right _ hK
      have hinj : Set.InjOn (fun i : ℕ => j - i) (Finset.range j : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp at hab
        omega
      rw [← Finset.sum_image hinj]
      exact hf.sum_le_tsum _ (fun m _ => hf₀ m)
    _ ≤ _ := by
      rw [mul_assoc]
      change (∑' m, f m) * K ≤ (1 + ∑' m, f m) * K
      gcongr
      linarith

end SigmaModel

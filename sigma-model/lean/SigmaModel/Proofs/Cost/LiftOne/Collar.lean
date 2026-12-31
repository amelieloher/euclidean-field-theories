module

public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore

/-! Uniform one-label lift collar, L4802 and L4915. -/

public section

namespace SigmaModel.CostLiftOne

theorem collar_scale (n L : ℕ) (hL : 2 ≤ L) (M : ℝ) (hM : 0 ≤ M) :
    ∃ Csupp : ℝ, 1 ≤ Csupp ∧ ∀ (j : ℕ) (β : ℝ) (b B : ℕ → ℝ),
      ScaleBounds n L j β M b B → ∀ i k, i ≤ k → k ≤ j →
      (∑ l ∈ Finset.Ico i k, (L : ℝ)^l * (L + Real.log (b l)^18)) +
        10 * (L : ℝ)^i ≤ Csupp * (L : ℝ)^k * (1+Real.log (B k))^18 := by
  obtain ⟨G, hG, hgeom⟩ := geometric_lag_sum 18
  let A := 1 + increment n L + M
  have hc : 0 ≤ increment n L := le_max_left _ _
  have hA : 1 ≤ A := by dsimp [A]; linarith
  let C := (L : ℝ) + A^18
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨10 + G*C, (by norm_num : (1 : ℝ) ≤ 10).trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ G) hC)), ?_⟩
  intro j β b B S i k hi hk
  let σ := 1+Real.log (B k)
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith [Real.log_nonneg (S.strength k hk)]
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hsum : (∑ l ∈ Finset.Ico i k, (L : ℝ)^l * (L + Real.log (b l)^18)) ≤
      C * σ^18 * (G * (L : ℝ)^k) := by
    calc
      _ ≤ ∑ l ∈ Finset.Ico i k, C * σ^18 * ((L : ℝ)^l * (1+(k-l : ℕ))^18) := by
        apply Finset.sum_le_sum
        intro l hl
        have hl' := (Finset.mem_Ico.mp hl).2.le
        have hb := S.log_bound hM hl' hk
        have hlog := Real.log_nonneg (S.nominal l (hl'.trans hk))
        have hlag : 1 ≤ 1+((k-l : ℕ) : ℝ) := le_add_of_nonneg_right (by positivity)
        have hpow := pow_le_pow_left₀ hlog hb 18
        rw [mul_pow, mul_pow] at hpow
        calc
          _ ≤ (L : ℝ)^l * (L + A^18 * σ^18 * (1+(k-l : ℕ))^18) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) (by positivity)
          _ ≤ _ := by
            have h : 1 ≤ σ^18 * (1+((k-l : ℕ) : ℝ))^18 :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ hlag)
            calc
              _ ≤ (L : ℝ)^l * ((L : ℝ) * (σ^18 * (1+(k-l : ℕ))^18) +
                  A^18 * (σ^18 * (1+(k-l : ℕ))^18)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [mul_assoc (A^18)]
                exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) L) h) le_rfl
              _ = _ := by
                change _ = ((L : ℝ) + A^18) * σ^18 * ((L : ℝ)^l * (1+(k-l : ℕ))^18)
                rw [← add_mul]
                ac_rfl
      _ ≤ ∑ l ∈ Finset.range k, C * σ^18 * ((L : ℝ)^l * (1+(k-l : ℕ))^18) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
          (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hgeom L k hL) (by positivity)
  have hpow := pow_le_pow_right₀ hL' hi
  have hpow' : (L : ℝ)^i ≤ (L : ℝ)^k * σ^18 :=
    hpow.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hσ))
  calc
    _ ≤ C * σ^18 * (G * (L : ℝ)^k) + 10 * ((L : ℝ)^k * σ^18) :=
      add_le_add hsum (mul_le_mul_of_nonneg_left hpow' (by norm_num))
    _ = (G*C) * ((L : ℝ)^k * σ^18) + 10 * ((L : ℝ)^k * σ^18) := by ac_rfl
    _ = (G*C+10) * ((L : ℝ)^k * σ^18) := by rw [add_mul]
    _ = _ := by
      change _ = (10+G*C) * (L : ℝ)^k * σ^18
      ac_rfl

end SigmaModel.CostLiftOne


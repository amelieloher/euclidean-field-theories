module

public import SigmaModel.Proofs.Spin.Contraction.Scales

/-!
# The numerical contraction factor

L3470. Use the same uniform coefficient for the two leading terms.
The output size bound absorbs the remaining full-tensor error in the
first seminorm; the second retains the single noise factor.
-/

public section

namespace SigmaModel.SpinContraction

/-- The output moment powers 6 and 10 yield the same side-length choice. -/
theorem contraction_arithmetic_for_side (B : ℝ) (hB : 0 ≤ B) (L : ℕ) [NeZero L]
    (hL : 8 * (2 : ℝ) ^ 10 * B ≤ L) (C : ℝ) (d : ℕ) (hC : 0 ≤ C) :
      ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ A N N₁ : ℝ,
        b₀ ≤ b → 1 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
        1 ≤ A → A ≤ 97 * σ ^ 2 → 0 ≤ N → 0 ≤ N₁ →
        let g := spinNoise b
        let M := 2 * B / L + C * g * σ ^ d
        M * (2 * A) ^ 6 * N + C * g * N * A ^ 7 + C * g * N ≤
          N / 3 * A ^ 6 ∧
        M * (2 * A) ^ 10 * N₁ + C * g * N * A ^ 8 + C * g * N ≤
          (N₁ / 3 + 2 * C * g * N) * A ^ 10 := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hcoef : (2 : ℝ) ^ 10 * (2 * B / L) ≤ 1 / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hLp).2
    linarith only [hL]
  let k := max d 2
  let K := (2 : ℝ) ^ 10 * C + 98 * C + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨b₀, hb₀, H⟩ := noise_mul_log_pow_small k (ε := (12 * K)⁻¹) (by positivity)
  refine ⟨b₀, hb₀, ?_⟩
  intro b σ A N N₁ hb hσ hs hA hAs hN hN₁ g M
  have hg : 0 ≤ g := by dsimp only [g, spinNoise]; positivity
  have hσ₀ : 0 ≤ σ := zero_le_one.trans hσ
  have hsmall := H b σ hb hσ₀ hs
  have hd : σ ^ d ≤ σ ^ k := pow_le_pow_right₀ hσ (le_max_left _ _)
  have h₂ : σ ^ 2 ≤ σ ^ k := pow_le_pow_right₀ hσ (le_max_right _ _)
  have h₁ : 1 ≤ σ ^ k := one_le_pow₀ hσ
  have hε : K * (g * σ ^ k) ≤ 1 / 12 := by
    refine (mul_le_mul_of_nonneg_left hsmall hK.le).trans_eq ?_
    field_simp
  have hm : 0 ≤ M := by dsimp only [M]; positivity
  have h10 : (2 : ℝ) ^ 10 * M + C * g * (A + 1) ≤ 1 / 3 := by
    have H₁ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 : ℝ) ^ 10 * C * g)
    have H₂ := mul_le_mul_of_nonneg_left hAs (mul_nonneg hC hg)
    have H₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 97 * C * g)
    have H₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hC hg)
    dsimp only [M, K] at *
    nlinarith only [hcoef, H₁, H₂, H₃, H₄, hε, mul_nonneg hg (pow_nonneg hσ₀ k)]
  have h6 : (2 : ℝ) ^ 6 * M + C * g * (A + 1) ≤ 1 / 3 := by
    have H := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 6 ≤ 2 ^ 10) hm
    linarith only [H, h10]
  have hA6 := one_le_pow₀ (n := 6) hA
  have hA10 := one_le_pow₀ (n := 10) hA
  have hA8 : A ^ 8 ≤ A ^ 10 := pow_le_pow_right₀ hA (by decide)
  constructor
  · rw [mul_pow]
    have HH := mul_le_mul_of_nonneg_right h6 (mul_nonneg hN (pow_nonneg (zero_le_one.trans hA) 6))
    have H := mul_le_mul_of_nonneg_left hA6 (by positivity : 0 ≤ C * g * N)
    rw [show A ^ 7 = A ^ 6 * A by ring]
    nlinarith only [HH, H]
  · rw [mul_pow]
    have hcoef' : (2 : ℝ) ^ 10 * M ≤ 1 / 3 :=
      h10.trans' (le_add_of_nonneg_right (by positivity))
    have H := mul_le_mul_of_nonneg_right hcoef'
      (mul_nonneg hN₁ (pow_nonneg (zero_le_one.trans hA) 10))
    have H₁ := mul_le_mul_of_nonneg_left hA8 (by positivity : 0 ≤ C * g * N)
    have H₂ := mul_le_mul_of_nonneg_left hA10 (by positivity : 0 ≤ C * g * N)
    nlinarith only [H, H₁, H₂]

end SigmaModel.SpinContraction

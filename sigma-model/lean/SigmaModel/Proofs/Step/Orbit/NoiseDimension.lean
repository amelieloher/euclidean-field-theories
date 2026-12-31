module

public import SigmaModel.Proofs.Step.Long.Region

/-! Polynomial dimension of the noise space in the range M alone (L1853–L1856). -/

public section

namespace SigmaModel.Orbit

open OrbitDomination MovedLongAux

theorem noise_dimension (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M → X.g.side ≤ X.M →
      x ∈ Q →
      1 + (Fintype.card (X.free (X.regionOf x Q) ∅ × Fin n) : ℝ) ≤
        C * (X.M : ℝ) ^ 4 * (1 + (X.T.load X.M Q : ℝ)) ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hd⟩ := region_diameter
  let B := (2 * C₁ + 3) ^ 2 * 21 ^ 2
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1 + n * B, by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hB₀], ?_⟩
  intro 𝕜 G G' _ _ _ X x Q hg hc hM hside hx
  let H := 1 + (X.T.load X.M Q : ℝ)
  have hH : 1 ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) (X.T.load X.M Q)]
  have hM' : (1 : ℝ) ≤ X.M := by exact_mod_cast hM
  have hMH : 1 ≤ (X.M : ℝ) * H := one_le_mul_of_one_le_of_one_le hM' hH
  have hcard := card_of_diameter X.T' (X.regionOf x Q) (X.T.blockOf X.g X.T' x)
    (C₁ * X.M * H) (by positivity [show 0 ≤ C₁ from zero_le_one.trans hC₁])
    (hd X x Q hg hc hM hx)
  have hcard' : ((X.regionOf x Q).card : ℝ) ≤
      (2 * C₁ + 3) ^ 2 * (X.M : ℝ) ^ 2 * H ^ 2 := by
    refine hcard.trans ?_
    calc
      _ ≤ ((2 * C₁ + 3) * (X.M * H)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [mul_nonneg (show 0 ≤ C₁ by linarith)
          (show 0 ≤ (X.M : ℝ) * H by positivity), hMH]
      _ = _ := by ring
  have hblock := IntegralBase.block_card_bound X hg X.g.side (Or.inl rfl)
  have hblock' : (X.g.block.card : ℝ) ≤ 21 ^ 2 * (X.M : ℝ) ^ 2 := by
    have h : (X.g.block.card : ℝ) ≤ (20 * (X.g.side : ℝ) + 1) ^ 2 := by exact_mod_cast hblock
    refine h.trans ?_
    calc
      _ ≤ (21 * (X.M : ℝ)) ^ 2 := by
        have h₁ : (X.g.side : ℝ) ≤ X.M := by exact_mod_cast hside
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hfree := IntegralBase.free_card_bound X (X.regionOf x Q) ∅
  have hfree' : ((X.free (X.regionOf x Q) ∅).card : ℝ) ≤ B * (X.M : ℝ) ^ 4 * H ^ 2 := by
    have hh : ((X.free (X.regionOf x Q) ∅).card : ℝ) ≤
        (X.regionOf x Q).card * (X.g.block.card : ℝ) := by exact_mod_cast hfree
    refine hh.trans ?_
    calc
      _ ≤ ((2 * C₁ + 3) ^ 2 * (X.M : ℝ) ^ 2 * H ^ 2) *
          (21 ^ 2 * (X.M : ℝ) ^ 2) :=
        mul_le_mul hcard' hblock' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by dsimp [B]; ring
  have hdim : (Fintype.card (X.free (X.regionOf x Q) ∅ × Fin n) : ℝ) ≤
      n * (B * (X.M : ℝ) ^ 4 * H ^ 2) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hfree' (by positivity)
  have hone : 1 ≤ (X.M : ℝ) ^ 4 * H ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM') (one_le_pow₀ hH)
  nlinarith only [hdim, hone]

end SigmaModel.Orbit

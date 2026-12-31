module

public import SigmaModel.Proofs.Step.Long.Region

/-! Cardinality bounds for the old term and its prediction region (L1820–L1823). -/

public section

namespace SigmaModel.MovedLongAux

open OrbitDomination

/-- The number of noise coordinates and the total number of cutoffs have a uniform
polynomial bound in the window scale and the old load. -/
theorem sizes (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G)),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M → X.g.side ≤ X.M →
      1 ≤ X.big → (X.M : ℝ) ≤ X.big → x ∈ Q → X.T.sites E ⊆ Q →
      let H := 1 + (X.T.load X.M Q : ℝ)
      1 + ((angleSites X x Q).card : ℝ) + E.card ≤ C * X.big ^ 4 * H ^ 2 ∧
      1 + (Fintype.card (X.free (X.regionOf x Q) ∅ × Fin n) : ℝ) ≤
        C * X.big ^ 4 * H ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hd⟩ := region_diameter
  obtain ⟨C₂, hC₂, hl⟩ := LoadSize.proof
  let B := (2 * C₁ + 3) ^ 2 * 21 ^ 2
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(1 + B + 2 * C₂) + (1 + (n : ℝ) * B), ?_, ?_⟩
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hB₀]
  intro 𝕜 G G' _ _ _ X x Q E hg hc hM hside hbig hM' hx hE H
  have hH : 1 ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) (X.T.load X.M Q)]
  have hMH : 1 ≤ (X.M : ℝ) * H := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) hH
  have hcard := card_of_diameter X.T' (X.regionOf x Q) (X.T.blockOf X.g X.T' x)
    (C₁ * X.M * H) (by positivity [show 0 ≤ C₁ from zero_le_one.trans hC₁])
    (hd X x Q hg hc hM hx)
  have hcard' : ((X.regionOf x Q).card : ℝ) ≤
      (2 * C₁ + 3) ^ 2 * (X.M : ℝ) ^ 2 * H ^ 2 := by
    refine hcard.trans ?_
    calc
      _ ≤ ((2 * C₁ + 3) * (X.M * H)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [mul_nonneg (show 0 ≤ C₁ by linarith) (show 0 ≤ (X.M : ℝ) * H by positivity),
          hMH]
      _ = _ := by ring
  have hblock := IntegralBase.block_card_bound X hg X.g.side (Or.inl rfl)
  have hblock' : (X.g.block.card : ℝ) ≤ 21 ^ 2 * (X.M : ℝ) ^ 2 := by
    have h : (X.g.block.card : ℝ) ≤ (20 * (X.g.side : ℝ) + 1) ^ 2 := by exact_mod_cast hblock
    refine h.trans ?_
    calc
      _ ≤ (21 * (X.M : ℝ)) ^ 2 := by
        have h₁ : (X.g.side : ℝ) ≤ X.M := by exact_mod_cast hside
        have h₂ : (1 : ℝ) ≤ X.M := by exact_mod_cast hM
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hfree := IntegralBase.free_card_bound X (X.regionOf x Q) ∅
  have hfree' : ((X.free (X.regionOf x Q) ∅).card : ℝ) ≤ B * X.big ^ 4 * H ^ 2 := by
    have hh : ((X.free (X.regionOf x Q) ∅).card : ℝ) ≤
        (X.regionOf x Q).card * (X.g.block.card : ℝ) := by exact_mod_cast hfree
    refine hh.trans ?_
    calc
      _ ≤ ((2 * C₁ + 3) ^ 2 * (X.M : ℝ) ^ 2 * H ^ 2) *
          (21 ^ 2 * (X.M : ℝ) ^ 2) :=
        mul_le_mul hcard' hblock' (Nat.cast_nonneg _) (by positivity)
      _ = B * (X.M : ℝ) ^ 4 * H ^ 2 := by dsimp [B]; ring
      _ ≤ _ := by gcongr
  have hang : ((angleSites X x Q).card : ℝ) ≤ B * X.big ^ 4 * H ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hfree'
  have hEcard : (E.card : ℝ) ≤ 2 * (Q.card : ℝ) := by
    have hs : E ⊆ Q ×ˢ Finset.univ := by
      intro e he
      exact Finset.mem_product.mpr
        ⟨hE (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)), Finset.mem_univ _⟩
    have hh := Finset.card_le_card hs
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hh
    exact_mod_cast (by omega : E.card ≤ 2 * Q.card)
  have hQ := (hl G X.T X.M Q hM).2.2.2.1
  have hE' : (E.card : ℝ) ≤ 2 * C₂ * X.big ^ 4 * H ^ 2 := by
    refine hEcard.trans ((mul_le_mul_of_nonneg_left hQ (by norm_num)).trans ?_)
    have hM4 : (X.M : ℝ) ^ 2 ≤ X.big ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hM' _).trans (pow_le_pow_right₀ hbig (by omega))
    have hload : (X.T.load X.M Q : ℝ) ≤ H ^ 2 := by
      dsimp [H]
      nlinarith [Nat.cast_nonneg (α := ℝ) (X.T.load X.M Q)]
    calc
      _ = 2 * C₂ * (X.M : ℝ) ^ 2 * X.T.load X.M Q := by ring
      _ ≤ _ := by gcongr
  have hdim : (Fintype.card (X.free (X.regionOf x Q) ∅ × Fin n) : ℝ) ≤
      n * (B * X.big ^ 4 * H ^ 2) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hfree' (by positivity)
  have hone : 1 ≤ X.big ^ 4 * H ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbig) (one_le_pow₀ hH)
  constructor
  · nlinarith only [hone, hang, hE', 
      mul_nonneg (show 0 ≤ 1 + (n : ℝ) * B by positivity)
        (show 0 ≤ X.big ^ 4 * H ^ 2 by positivity)]
  · nlinarith only [hone, hdim,
      mul_nonneg (show 0 ≤ 1 + B + 2 * C₂ by positivity)
        (show 0 ≤ X.big ^ 4 * H ^ 2 by positivity)]

end SigmaModel.MovedLongAux

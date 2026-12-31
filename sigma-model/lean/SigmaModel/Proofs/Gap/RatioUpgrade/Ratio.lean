module

public import SigmaModel.Proofs.Gap.RatioUpgrade.Upgrade

/-! # GapRatio, P2:L5955–5964 and P2:L6048–6054
The entropy seed and the half-step induction over its exponent.
-/

public section

namespace SigmaModel

open Gap

namespace GapRatio

private theorem ratioAt_mono {X : Type*} [MeasurableSpace X] {F : Family X}
    {a b : ℝ} (hab : a ≤ b) (h : F.ratioAt b) : F.ratioAt a := by
  intro A M hA hM
  obtain ⟨C, hC, h⟩ := h A M hA hM
  refine ⟨C, hC, fun j r hr D hD hw hl => h j r hr D hD hw (hl.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hab) (by linarith)

end GapRatio

/-- Half-step induction for the pointwise density ratios across an annulus. -/
theorem GapRatio.proof_of (annulus : GapAnnulus.Stmt) (seed : GapRingEntropyBase.Stmt)
    (polynomial : GapRatioPolynomial.Stmt) (step : GapRingEntropyStep.Stmt) : GapRatio.Stmt := by
  intro X _ _ F hF hsel a ha
  have htv := annulus X F hF hsel
  have upgrade := GapRatioUpgrade.proof X F hF htv
  have one_le (k : ℕ) : (1 : ℝ) ≤ 1 + k / 2 := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  have entropy_at (k : ℕ) : F.centralEntropy (1 + k / 2) := by
    induction k with
    | zero => simpa using seed X F hF hsel
    | succ k ih =>
        have hk := one_le k
        have hr := upgrade _ hk (polynomial X F hF _ hk ih)
        rw [show 1 + ((k + 1 : ℕ) : ℝ) / 2 = (1 + (k : ℝ) / 2) + 1/2 by
          push_cast
          ring]
        exact step X F hF _ hk hr
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * a)
  exact GapRatio.ratioAt_mono (show a ≤ 1 + (k : ℝ) / 2 by linarith)
    (upgrade _ (one_le k) (polynomial X F hF _ (one_le k) (entropy_at k)))

end SigmaModel

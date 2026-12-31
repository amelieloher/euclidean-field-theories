module

public import Phi44.Defs.S12.WeakCalculus

/-!
# Combining the pairing estimates

At line 5323, the auxiliary spin pairing cancels the intermediate
gradient up to the shorter corrector's mean. The mobility estimate
controls the remaining scalar multiple of the first gradient.
-/

namespace Phi44.Proofs.TwoGrad

/-- The mobility comparison enters the last estimate multiplied
by the size of the first, normalized gradient pairing. -/
public theorem final_pairing_le
    (target raw clipped first second : ℂ)
    {s α n A B C D E : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) (hD : 0 ≤ D)
    (hRaw : s * ‖target - raw‖ ≤ A)
    (hClip : s * ‖raw - clipped‖ ≤ B)
    (hSplit : clipped = first - (α : ℂ) * second)
    (hSpin : s * ‖second - (n : ℂ) * first‖ ≤ C)
    (hFirst : s * ‖first‖ ≤ D) (hMean : |1 - α * n| ≤ E) :
    s * ‖target‖ ≤ A + B + α * C + D * E := by
  have he : target = (target - raw) + (raw - clipped) + clipped := by ring
  have hC₀ : clipped = -((α : ℂ) * (second - (n : ℂ) * first)) +
      ((1 - α * n : ℝ) : ℂ) * first := by
    rw [hSplit, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
    ring
  have hC₁ : s * ‖clipped‖ ≤ α * C + D * E := by
    rw [hC₀]
    calc
      _ ≤ s * (α * ‖second - (n : ℂ) * first‖ + |1 - α * n| * ‖first‖) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα, Real.norm_eq_abs]
            using norm_add_le (-((α : ℂ) * (second - (n : ℂ) * first)))
              (((1 - α * n : ℝ) : ℂ) * first)) hs
      _ = α * (s * ‖second - (n : ℂ) * first‖) + (s * ‖first‖) * |1 - α * n| := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hSpin hα)
        (mul_le_mul hFirst hMean (abs_nonneg _) hD)
  calc
    _ ≤ s * (‖target - raw‖ + ‖raw - clipped‖ + ‖clipped‖) := by
      apply mul_le_mul_of_nonneg_left _ hs
      refine (congrArg norm he).le.trans ((norm_add_le ((target - raw) + (raw - clipped)) clipped).trans ?_)
      exact add_le_add (norm_add_le (target - raw) (raw - clipped)) le_rfl
    _ = s * ‖target - raw‖ + s * ‖raw - clipped‖ + s * ‖clipped‖ := by ring
    _ ≤ _ := (add_le_add (add_le_add hRaw hClip) hC₁).trans_eq (by ring)

/-- Insert the tapered field, multiply by the two correctors,
then replace the averaged field by its mean times the test. -/
public theorem inserted_pairing_le
    (second tapered corrected averaged first : ℂ)
    {s n A B C D : ℝ} (hs : 0 ≤ s)
    (hTaper : s * ‖second - tapered‖ ≤ A)
    (hInsert : s * ‖tapered - corrected‖ ≤ B)
    (hDivergence : s * ‖corrected - averaged‖ ≤ C)
    (hAverage : s * ‖averaged - (n : ℂ) * first‖ ≤ D) :
    s * ‖second - (n : ℂ) * first‖ ≤ A + B + C + D := by
  have h : second - (n : ℂ) * first =
      ((second - tapered) + (tapered - corrected)) +
      ((corrected - averaged) + (averaged - (n : ℂ) * first)) := by ring
  calc
    _ ≤ s * ((‖second - tapered‖ + ‖tapered - corrected‖) +
        (‖corrected - averaged‖ + ‖averaged - (n : ℂ) * first‖)) :=
      mul_le_mul_of_nonneg_left ((congrArg norm h).le.trans
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)))) hs
    _ = (s * ‖second - tapered‖ + s * ‖tapered - corrected‖) +
        (s * ‖corrected - averaged‖ + s * ‖averaged - (n : ℂ) * first‖) := by ring
    _ ≤ _ := (add_le_add (add_le_add hTaper hInsert) (add_le_add hDivergence hAverage)).trans_eq (by ring)

/-- After the fixed-depth cancellation is available, insert
the errors from the transfer and clipping. -/
public theorem clipped_terminal_pairing_le (target raw clipped : ℂ)
    {s A B C : ℝ} (hs : 0 ≤ s)
    (hRaw : s * ‖target - raw‖ ≤ A)
    (hClip : s * ‖raw - clipped‖ ≤ B)
    (hBand : s * ‖clipped‖ ≤ C) :
    s * ‖target‖ ≤ A + B + C := by
  have he : target = (target - raw) + (raw - clipped) + clipped := by ring
  calc
    _ ≤ s * (‖target - raw‖ + ‖raw - clipped‖ + ‖clipped‖) :=
      mul_le_mul_of_nonneg_left ((congrArg (norm : ℂ → ℝ) he).le.trans
        ((norm_add_le ((target - raw) + (raw - clipped)) clipped).trans
          (add_le_add (norm_add_le (target - raw) (raw - clipped)) le_rfl))) hs
    _ = s * ‖target - raw‖ + s * ‖raw - clipped‖ + s * ‖clipped‖ := by ring
    _ ≤ _ := add_le_add (add_le_add hRaw hClip) hBand

end Phi44.Proofs.TwoGrad

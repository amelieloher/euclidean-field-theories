module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.TwoGrad.ClippingError

/-!
# Error from replacing the test in the transferred pairing

The estimate at line 5262 applies componentwise to translated
events. The per-site second moment cancels the factor coming
from the number of sites of the test field.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- A common restricted second moment suffices for both terms
of the transferred pairing. -/
public theorem clipped_transfer_pairing_le {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} (v q w G H : (X → ℝ) → Y → ℂ)
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) (hq : ∀ i, MemLp (fun φ => q φ i) 2 μ)
    (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ)
    (hH : ∀ i, MemLp (fun φ => H φ i) 2 μ)
    (E : Y → Set (X → ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hEq : ∀ i φ, φ ∉ E i → q φ i = w φ i) (hB : ∀ i φ, ‖q φ i - w φ i‖ ≤ ‖q φ i‖)
    {σ ε K A α B : ℝ} (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hα : 0 ≤ α) (_hA : 0 ≤ A)
    (hApprox : (sqNormField μ (q - v)).toReal ≤ ε ^ 2)
    (hQN : σ * (sqNormField μ q).toReal ≤ 4 * K ^ 2)
    (hGN : Real.sqrt (sqNormField μ G).toReal ≤ A)
    (hHN : Real.sqrt (sqNormField μ H).toReal ≤ A)
    (hGrare : ∀ i, (∫ φ in E i, ‖G φ i‖ ^ 2 ∂μ) ≤ B)
    (hHrare : ∀ i, (∫ φ in E i, ‖H φ i‖ ^ 2 ∂μ) ≤ B) :
    Real.sqrt σ * ‖(l2InnerField μ v G - (α : ℂ) * l2InnerField μ v H) -
      (l2InnerField μ w G - (α : ℂ) * l2InnerField μ w H)‖ ≤
      (1 + α) * (Real.sqrt σ * ε * A + 2 * K * Real.sqrt ((Fintype.card Y : ℝ) * B)) := by
  have he : Real.sqrt (sqNormField μ (q - v)).toReal ≤ ε := by
    simpa only [Real.sqrt_sq hε] using Real.sqrt_le_sqrt hApprox
  have hqN : Real.sqrt σ * Real.sqrt (sqNormField μ q).toReal ≤ 2 * K := by
    rw [← Real.sqrt_mul hσ]
    calc
      _ ≤ Real.sqrt ((2 * K) ^ 2) := Real.sqrt_le_sqrt (hQN.trans_eq (by ring))
      _ = _ := Real.sqrt_sq (by positivity)
  have hpair (J : (X → ℝ) → Y → ℂ) (hJ : ∀ i, MemLp (fun φ => J φ i) 2 μ)
      (hJN : Real.sqrt (sqNormField μ J).toReal ≤ A)
      (hJrare : ∀ i, (∫ φ in E i, ‖J φ i‖ ^ 2 ∂μ) ≤ B) :
      Real.sqrt σ * ‖l2InnerField μ v J - l2InnerField μ w J‖ ≤
        Real.sqrt σ * ε * A + 2 * K * Real.sqrt ((Fintype.card Y : ℝ) * B) := by
    have hr : (∑ i, ∫ φ in E i, ‖J φ i‖ ^ 2 ∂μ) ≤ (Fintype.card Y : ℝ) * B := by
      calc
        _ ≤ ∑ _ : Y, B := Finset.sum_le_sum fun i _ => hJrare i
        _ = _ := by simp
    have hh := clipping_pairing_error_le v q w J hv hq hw hJ E hE hEq hB
    calc
      _ ≤ Real.sqrt σ * _ := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
      _ = Real.sqrt σ * (Real.sqrt (sqNormField μ (q - v)).toReal * Real.sqrt (sqNormField μ J).toReal) +
          (Real.sqrt σ * Real.sqrt (sqNormField μ q).toReal) *
            Real.sqrt (∑ i, ∫ φ in E i, ‖J φ i‖ ^ 2 ∂μ) := by ring
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul he hJN (Real.sqrt_nonneg _) hε) (Real.sqrt_nonneg _))
          (mul_le_mul hqN (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by positivity)) |>.trans_eq (by ring)
  let a := l2InnerField μ v G - l2InnerField μ w G
  let b := l2InnerField μ v H - l2InnerField μ w H
  have hs : l2InnerField μ v G - (α : ℂ) * l2InnerField μ v H -
      (l2InnerField μ w G - (α : ℂ) * l2InnerField μ w H) = a - (α : ℂ) * b := by
    dsimp only [a,b]
    ring
  rw [hs]
  calc
    _ ≤ Real.sqrt σ * (‖a‖ + α * ‖b‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα] using
        (norm_sub_le a ((α : ℂ) * b))
    _ = Real.sqrt σ * ‖a‖ + α * (Real.sqrt σ * ‖b‖) := by ring
    _ ≤ _ := (add_le_add (hpair G hG hGN hGrare)
      (mul_le_mul_of_nonneg_left (hpair H hH hHN hHrare) hα)).trans_eq (by ring)

end Phi44.Proofs.TwoGrad

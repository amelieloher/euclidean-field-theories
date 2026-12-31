module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! Moment bounds for finitely supported weighted sums (L7922–L7927). -/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.SpinLpLe

/-- Finite support in the outer index suffices for a countable array of weighted
finite sums, with cost the absolute sum of the weights. -/
theorem weighted_tsum {Ω I J E : Type} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0}
    (hp : 1 ≤ p) (w : I → J → ℝ) (u : I → J → Ω → E)
    (S : Finset I) (hs : ∀ i ∉ S, ∀ j, w i j = 0) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i j, SpinLpLe μ p (u i j) C) :
    SpinLpLe μ p (fun q => ∑' i, ∑ j, w i j • u i j q)
      (C * ∑' i, ∑ j, |w i j|) := by
  have hrow (i : I) :
      SpinLpLe μ p (fun q => ∑ j, w i j • u i j q) (C * ∑ j, |w i j|) := by
    have h := SpinLpLe.sum hp Finset.univ (fun j => w i j • u i j)
      (fun j => |w i j| * C) (fun j _ => (hu i j).smul (w i j))
      (fun j _ => mul_nonneg (abs_nonneg _) hC)
    convert h using 1
    · funext q
      simp only [Finset.sum_apply, Pi.smul_apply]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h := SpinLpLe.sum hp S (fun i q => ∑ j, w i j • u i j q)
    (fun i => C * ∑ j, |w i j|) (fun i _ => hrow i)
    (fun _ _ => mul_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  convert h using 1
  · funext q
    rw [Finset.sum_apply]
    exact tsum_eq_sum (fun i hi => by simp [hs i hi])
  · rw [← Finset.mul_sum, tsum_eq_sum (s := S)]
    intro i hi
    simp [hs i hi]

end SigmaModel.SpinLpLe

module

public import SigmaModel.Proofs.Lift.Range.ChartMatrix

/-! Locality of the polynomial Gaussian covariance and its mean for LiftUncutRange,
L3950 and L4016. -/

public section

open scoped Matrix
namespace SigmaModel.LiftRange.ChartStencil

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] {n : ℕ}
variable {D : LiftChart X Y n} {ν : Y → ℝ} {R : ℝ} (h : ChartStencil D ν R)

local notation "ρ" => coordRadius D ν

include h in
theorem covariance_range (s C : ℝ) (V : Config Y n) (i j : X × Fin n)
    (hij : 2 * (⌈s ^ 2⌉₊ : ℝ) * R < |ρ i - ρ j|) :
    liftGaussianCov s C (D.precision V) i j = 0 :=
  cov_range ρ h.nonneg (h.precision_range V) s C i j hij

include h in
theorem covariance_row_eq (s C : ℝ) {V V' : Config Y n} (i j : X × Fin n)
    (hV : ∀ Y, ν Y ≤ ρ i + (2 * (⌈s ^ 2⌉₊ : ℝ) + 1) * R → V Y = V' Y) :
    liftGaussianCov s C (D.precision V) i j =
      liftGaussianCov s C (D.precision V') i j := by
  apply cov_agree ρ h.nonneg (h.precision_range V)
    (cap := ρ i + 2 * (⌈s ^ 2⌉₊ : ℝ) * R) _ s C i j le_rfl
  intro k l hk
  apply h.precision_row_eq (i := k)
  intro Y hY
  exact hV Y (by linarith)

include h in
theorem mean_eq (s C : ℝ) {V V' : Config Y n} (i : X × Fin n)
    (hV : ∀ Y, ν Y ≤ ρ i + (2 * (⌈s ^ 2⌉₊ : ℝ) + 1) * R → V Y = V' Y) :
    liftGaussianMean (liftGaussianCov s C (D.precision V)) (D.drift V) i =
      liftGaussianMean (liftGaussianCov s C (D.precision V')) (D.drift V') i := by
  unfold liftGaussianMean
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← h.covariance_row_eq s C i j hV]
  by_cases hj : ρ j ≤ ρ i + 2 * (⌈s ^ 2⌉₊ : ℝ) * R
  · rw [h.drift_eq j (fun Y hY => hV Y (by linarith))]
  · rw [h.covariance_range s C V i j (by
      linarith [lt_of_not_ge hj, neg_abs_le (ρ i - ρ j)]), zero_mul, zero_mul]

end SigmaModel.LiftRange.ChartStencil

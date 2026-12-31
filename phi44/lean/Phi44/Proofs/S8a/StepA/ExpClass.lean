module

public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8a.StepA.JetGrowth
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Growth hypotheses for the conditional Gaussian identities

Positive-order derivative bounds imply the norm growth required by
Lemma 8.6 (iii). The value bound follows by integrating the first
derivative along the radial segment.
-/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {F : TorusField N → ℝ}

/-- The bound on the first derivative extends to the value by the mean
value theorem, allowing exponential growth at a larger rate. -/
public theorem stepA_hasExpGrowth_value (hF : ContDiff ℝ 1 F) {r A : ℝ} (hr : 0 ≤ r)
    (hA : 0 ≤ A) (h1 : DerivBound r 1 F A) : HasExpGrowthDerivsThrough 0 F := by
  let B : ℝ := (Fintype.card (Fin 1 → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD (φ : TorusField N) : ‖fderiv ℝ F φ‖ ≤ B * Real.exp ‖φ‖ := by
    rw [← norm_iteratedFDeriv_one]
    exact stepA_derivBound_norm hr hA h1 φ
  refine ⟨hF.of_le (by norm_num), ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  refine ⟨‖F 0‖ + B, 2, fun φ => ?_⟩
  rw [norm_iteratedFDeriv_zero]
  let S := Metric.closedBall (0 : TorusField N) ‖φ‖
  have hS : Convex ℝ S := convex_closedBall 0 ‖φ‖
  have hsub : ‖F φ - F 0‖ ≤ (B * Real.exp ‖φ‖) * ‖φ‖ := by
    have hh := hS.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hF.differentiable (by decide) x)
      (fun x hx => (hD x).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx)) hB))
      (x := (0 : TorusField N)) (y := φ)
      (Metric.mem_closedBall_self (norm_nonneg φ)) (Metric.mem_closedBall.mpr (by simp))
    simpa only [sub_zero] using hh
  have hexp : ‖φ‖ ≤ Real.exp ‖φ‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have he2 : Real.exp ‖φ‖ * Real.exp ‖φ‖ = Real.exp (2 * ‖φ‖) := by rw [← Real.exp_add, two_mul]
  calc
    ‖F φ‖ = ‖(F φ - F 0) + F 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F φ - F 0‖ + ‖F 0‖ := norm_add_le _ _
    _ ≤ (B * Real.exp ‖φ‖) * Real.exp ‖φ‖ + ‖F 0‖ :=
      add_le_add_left (hsub.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hB (Real.exp_nonneg _)))) _
    _ ≤ (‖F 0‖ + B) * Real.exp (2 * ‖φ‖) := by
      rw [mul_assoc, he2, add_mul, add_comm]
      exact add_le_add_left (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))) _

/-- Entrywise bounds through order (n), together with a first-order
bound, place a (C^n) function in the growth class of Lemma 8.6. -/
public theorem stepA_hasExpGrowth_through {n : ℕ} (hF : ContDiff ℝ n F)
    (hF₁ : ContDiff ℝ 1 F) {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A)
    (h1 : DerivBound r 1 F A) (h : ∀ j, 1 ≤ j → j ≤ n → DerivBound r j F A) :
    HasExpGrowthDerivsThrough n F := by
  refine ⟨hF, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · exact (stepA_hasExpGrowth_value hF₁ hr hA h1).2 0 le_rfl
  · exact ⟨(Fintype.card (Fin j → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2,
      1, fun φ => by simpa only [one_mul] using stepA_derivBound_norm hr hA (h j hj' hj) φ⟩

end Phi44.Proofs

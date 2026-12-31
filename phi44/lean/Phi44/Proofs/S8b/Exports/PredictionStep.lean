module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.PredictionStepSymmetry

/-!
# Propagating the third derivative of the prediction

The linear jet produces the term proportional to the running coupling,
and the zero-linear-jet part contracts in Proposition 8.22,
paper lines 2666–2670.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ContDiff

/-- The sum of the propagated linear jet and propagated remainder is
an odd observable with the sum of their derivative bounds. -/
public theorem exports_prediction_step_bound {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : IsRegularEnergy H)
    (j : TorusSite (b * N)) {r P A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    {F U : TorusField (b * N) → ℂ} {c : ℂ} (hF : F = c • wave j + U)
    (hU : ∀ φ, Integrable U (conditionalLaw b H φ))
    (hY : ∀ φ, Integrable (wave j) (conditionalLaw b H φ))
    (hObs : IsOddObservable (foldMomentum j : TorusSite N) (r / 2) 1 P (condExpStep b H U))
    (hW : ContDiff ℝ ∞ (condExpStep b H (wave j)))
    (hD : ∀ φ xs, ‖derivEntryC 3 (condExpStep b H (wave j)) φ xs‖ ≤
      A * (((b * N : ℕ) : ℝ) ^ 2)⁻¹ * envGrowth (2 * r) 1 xs φ) :
    IsOddObservable (foldMomentum j : TorusSite N) (r / 2) 1
      (P + ‖c‖ * A) (condExpStep b H F) := by
  let V := condExpStep b H U
  let Y := condExpStep b H (wave j)
  have he : condExpStep b H F = c • Y + V := by
    funext φ
    rw [hF]
    change (∫ ψ, c * wave j ψ + U ψ ∂conditionalLaw b H φ) = c * Y φ + V φ
    rw [integral_add ((hY φ).const_mul _) (hU φ), integral_const_mul]
    rfl
  rw [he]
  obtain ⟨hy, hyt⟩ := exports_step_wave_symmetries hH j
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hL : (L ∘ Y) = c • Y := rfl
  have hCY : ContDiff ℝ ∞ (c • Y) := hL ▸ L.contDiff.comp hW
  refine ⟨hCY.add hObs.1, ?_, ?_, ?_⟩
  · intro φ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy, hObs.2.1, mul_neg, neg_add_rev, add_comm, Y, V]
  · intro a φ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Y, V, hyt, hObs.2.2.1]
    ring
  · intro φ xs
    rw [one_smul]
    have h₃ : ContDiff ℝ 3 V := hObs.1.of_le (by simp)
    have hC₃ : ContDiff ℝ 3 (c • Y) := hCY.of_le (by simp)
    have hsum : derivEntryC 3 (c • Y + V) φ xs =
        c * derivEntryC 3 Y φ xs + derivEntryC 3 V φ xs := by
      unfold derivEntryC
      rw [iteratedFDeriv_add_apply hC₃.contDiffAt h₃.contDiffAt, _root_.add_apply, ← hL,
        L.iteratedFDeriv_comp_left (hW.of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt le_rfl]
      rfl
    have hEnv : envGrowth (2 * r) 1 xs φ ≤ envGrowth (r / 2) 1 xs φ :=
      envGrowth_antitone_rate (by linarith) (fun _ => by norm_num) xs φ
    have hEn : 0 ≤ envGrowth (r / 2) 1 xs φ := by
      unfold envGrowth
      exact Finset.sum_nonneg fun x _ => by simp only [Pi.one_apply, one_mul]; positivity
    have hN : (((b * N : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := by
      have hh : (N : ℝ) ≤ ((b * N : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left N (NeZero.pos b)
      exact inv_anti₀ (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))) (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    have hBD : ‖derivEntryC 3 Y φ xs‖ ≤ A * ((N : ℝ) ^ 2)⁻¹ * envGrowth (r / 2) 1 xs φ :=
      (hD φ xs).trans (((mul_le_mul_of_nonneg_left hEnv (by positivity))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hA) hEn))
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have hT := hObs.2.2.2 φ xs
    rw [one_smul] at hT
    rw [norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hBD (norm_nonneg _)) hT).trans_eq (by ring)

end Phi44.Proofs

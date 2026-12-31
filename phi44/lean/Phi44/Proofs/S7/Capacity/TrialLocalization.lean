module

public import Phi44.Proofs.S7.Capacity.EnergyComparison
import Phi44.Proofs.S7.Capacity.Multiplication
import Phi44.Proofs.S7.Capacity.LocalizationForms
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.ProfileTranslation
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localization of a capacity trial

Paper lines 1096, 1113 and 1122. The comparison and trial fields
are multiplied by the same cutoff, so the screened term localizes
their difference.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- A bound for the sum of the energies localized by an overlapping family. -/
public theorem capacity_trial_localization {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N b : ℕ) [NeZero N] [NeZero b] {I : Type} [Fintype I]
      (u f w : TorusField N) (_hw : ∀ x, 0 ≤ w x) (τ : I → TorusField N)
      (C L A : ℝ), 0 ≤ C → 0 ≤ L → 0 ≤ A →
      (∀ i x, 0 ≤ τ i x ∧ τ i x ≤ 1) →
      (∀ x, ((univ.filter fun i => τ i x ≠ 0).card : ℝ) ≤ C) →
      (∀ i x y, |τ i x - τ i y| ≤ (L / b) * torusDist x y) →
      ∀ P : Matrix (TorusSite N) (TorusSite N) ℝ, FormLE 0 P →
      (∀ x y, |P x y| ≤ A * env r w ![x, y]) →
      let Q := -laplacian N + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)
      ∑ i, capacityTrialEnergy Q P (fun x => τ i x * f x) (fun x => τ i x * u x) ≤
        (C + 1 + C * (3 + 16 * L ^ 2)) * capacityTrialEnergy Q P f u +
          (C + 2 * C ^ 2) * A * L ^ 2 * B * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u := by
  obtain ⟨B, hB, hLoc⟩ := capacity_weighted_localization hr
  refine ⟨B, hB, ?_⟩
  intro N b _ _ I _ u f w hw τ C L A hC hL hA hτ hcount hlip P hP hentry Q
  have hnear (i : I) (x : TorusSite N) (k : Fin 4) :
      |τ i (x + unitSite k) - τ i x| ≤ L / b := by
    refine (hlip i _ _).trans ?_
    have hdist : torusDist (x + unitSite k) x ≤ 1 := by
      exact (torusDist_le_dist1 _ _).trans (by simpa only [one_nsmul, Nat.cast_one] using (torusDist1_unit_nsmul_le x 1 k))
    exact (mul_le_mul_of_nonneg_left hdist (div_nonneg hL (Nat.cast_nonneg _))).trans_eq (mul_one _)
  have hq := capacity_screened_localization b (u - f) τ hC hτ hcount hnear
  have hp := hLoc N b u w hw τ C L A hC hL hA hτ hcount hlip P hP hentry
  have hE (u f : TorusField N) :
      capacityTrialEnergy Q P f u = u ⬝ᵥ (P *ᵥ u) + coerciveEnergy b (u - f) := rfl
  have he (i : I) :
      (fun x => τ i x * u x) - (fun x => τ i x * f x) = fun x => τ i x * (u - f) x := by
    funext x
    simp only [Pi.sub_apply, mul_sub]
  simp only [hE, he, sum_add_distrib]
  refine (add_le_add hp hq).trans ?_
  have hP₀ : 0 ≤ u ⬝ᵥ (P *ᵥ u) := by simpa only [zero_mulVec, dotProduct_zero] using hP u
  have hQ₀ := coercive_energy_nonneg b (u - f)
  nlinarith only [mul_nonneg (mul_nonneg hC (show 0 ≤ 3 + 16 * L ^ 2 by positivity)) hP₀,
    mul_nonneg (add_nonneg hC zero_le_one) hQ₀]

/-- Comparison-field multiplication with the matching minimizing
trial. The cost uses the size of the multiplier and the weighted
square sum of the original trial. -/
public theorem capacity_trial_mul {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N b : ℕ) [NeZero N] [NeZero b]
      (u f w a : TorusField N) (_hw : ∀ x, 0 ≤ w x)
      (A s : ℝ), 0 ≤ A → 0 ≤ s →
      (∀ x, |a x| ≤ s) →
      (∀ x y, |a x - a y| ≤ (s / b) * torusDist x y) →
      ∀ P : Matrix (TorusSite N) (TorusSite N) ℝ, FormLE 0 P →
      (∀ x y, |P x y| ≤ A * env r w ![x, y]) →
      let Q := -laplacian N + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)
      capacityTrialEnergy Q P (fun x => a x * f x) (fun x => a x * u x) ≤
        s ^ 2 * (9 * capacityTrialEnergy Q P f u + A * B * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u) := by
  obtain ⟨B, hB, hmul⟩ := capacity_compensated_mul hr
  refine ⟨B, hB, ?_⟩
  intro N b _ _ u f w a hw A s hA hs hval hlip P hP hentry Q
  have hnear (x : TorusSite N) (k : Fin 4) : |a (x + unitSite k) - a x| ≤ s / b := by
    refine (hlip _ _).trans ?_
    have hd : torusDist (x + unitSite k) x ≤ 1 := by
      exact (torusDist_le_dist1 _ _).trans (by simpa only [one_nsmul, Nat.cast_one] using (torusDist1_unit_nsmul_le x 1 k))
    exact (mul_le_mul_of_nonneg_left hd (div_nonneg hs (Nat.cast_nonneg _))).trans_eq (mul_one _)
  have hq := capacity_screened_mul b (u - f) a hval hnear
  have hp := hmul N b u w a hw A s hA hs hval hlip P hP hentry
  have he (u f : TorusField N) :
      capacityTrialEnergy Q P f u = u ⬝ᵥ (P *ᵥ u) + coerciveEnergy b (u - f) := rfl
  have hf : (fun x => a x * u x) - (fun x => a x * f x) = fun x => a x * (u - f) x := by
    funext x
    simp only [Pi.sub_apply, mul_sub]
  rw [he, he, hf]
  have hP₀ : 0 ≤ u ⬝ᵥ (P *ᵥ u) := by simpa only [zero_mulVec, dotProduct_zero] using hP u
  nlinarith only [hp, hq, mul_nonneg (sq_nonneg s) hP₀]

end Phi44.Proofs

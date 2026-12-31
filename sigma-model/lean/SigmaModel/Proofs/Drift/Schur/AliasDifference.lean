module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The difference of two scalar Schur symbols

Subtract the two principal-alias quotients at L2317–L2320. The numerator of the
nonprincipal term contains the two fine denominators needed at L2328–L2332.
-/

public section

namespace SigmaModel.DriftSchur

noncomputable section

open scoped BigOperators

variable {ι : Type} (s : Finset ι)

/-- The Schur denominator after removing the principal pole. -/
@[expose] def schurDenominator (w₀ d₀ : ℂ) (w d : ι → ℂ) : ℂ :=
  w₀ + d₀ * (1 + ∑ l ∈ s, w l / d l)

private theorem quotient_sub_quotient (w₀ d₀ d₀' : ℂ) (w d d' : ι → ℂ)
    (hD : schurDenominator s w₀ d₀ w d ≠ 0)
    (hD' : schurDenominator s w₀ d₀' w d' ≠ 0) :
    d₀ / schurDenominator s w₀ d₀ w d - d₀' / schurDenominator s w₀ d₀' w d' =
      (w₀ * (d₀ - d₀') + d₀ * d₀' * (∑ l ∈ s, (w l / d' l - w l / d l))) /
        (schurDenominator s w₀ d₀ w d * schurDenominator s w₀ d₀' w d') := by
  rw [div_sub_div _ _ hD hD', Finset.sum_sub_distrib]
  congr 1
  unfold schurDenominator
  ring

private theorem weighted_inverse_sub (w d d' : ℂ) (hd : d ≠ 0) (hd' : d' ≠ 0) :
    ‖w / d' - w / d‖ = ‖w‖ * (‖d - d'‖ / (‖d‖ * ‖d'‖)) := by
  rw [div_sub_div _ _ hd' hd, mul_comm d' w, ← mul_sub, norm_div,
    norm_mul w, norm_mul d', mul_div_assoc, mul_comm ‖d'‖ ‖d‖]

theorem schurQuotientDifference (w₀ d₀ d₀' : ℂ) (w d d' : ι → ℂ)
    {r m : ℝ} (hm : 0 < m)
    (hD : m ≤ ‖schurDenominator s w₀ d₀ w d‖)
    (hD' : m ≤ ‖schurDenominator s w₀ d₀' w d'‖)
    (hd : ∀ l ∈ s, d l ≠ 0 ∧ d' l ≠ 0 ∧ ‖d l - d' l‖ ≤ r * (‖d l‖ * ‖d' l‖)) :
    ‖d₀ / schurDenominator s w₀ d₀ w d - d₀' / schurDenominator s w₀ d₀' w d'‖ ≤
      (‖w₀‖ * ‖d₀ - d₀'‖ + ‖d₀‖ * ‖d₀'‖ * (r * ∑ l ∈ s, ‖w l‖)) / m ^ 2 := by
  have hD₀ := norm_pos_iff.mp (hm.trans_le hD)
  have hD₀' := norm_pos_iff.mp (hm.trans_le hD')
  rw [quotient_sub_quotient s w₀ d₀ d₀' w d d' hD₀ hD₀', norm_div, norm_mul]
  have hterm (l : ι) (hl : l ∈ s) : ‖w l / d' l - w l / d l‖ ≤ r * ‖w l‖ := by
    obtain ⟨hne, hne', hbound⟩ := hd l hl
    rw [weighted_inverse_sub _ _ _ hne hne', mul_comm r ‖w l‖]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (mul_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hne'))).mpr hbound)
      (norm_nonneg _)
  have hsum : ‖∑ l ∈ s, (w l / d' l - w l / d l)‖ ≤ r * ∑ l ∈ s, ‖w l‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hnum : ‖w₀ * (d₀ - d₀') + d₀ * d₀' * ∑ l ∈ s, (w l / d' l - w l / d l)‖ ≤
      ‖w₀‖ * ‖d₀ - d₀'‖ + ‖d₀‖ * ‖d₀'‖ * (r * ∑ l ∈ s, ‖w l‖) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hsum (mul_nonneg (norm_nonneg d₀) (norm_nonneg d₀')))
  have hprod : m ^ 2 ≤ ‖schurDenominator s w₀ d₀ w d‖ *
      ‖schurDenominator s w₀ d₀' w d'‖ := by
    rw [pow_two]
    exact mul_le_mul hD hD' hm.le (norm_nonneg _)
  have hnonneg : 0 ≤ ‖w₀‖ * ‖d₀ - d₀'‖ + ‖d₀‖ * ‖d₀'‖ * (r * ∑ l ∈ s, ‖w l‖) :=
    hnum.trans' (norm_nonneg _)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left hnonneg (sq_pos_of_pos hm) hprod)

section Trial

variable [DecidableEq ι] (l₀ : ι) (d b a : ι → ℂ)

/-- The alias coefficients of the prediction trial, with the principal pole removed. -/
@[expose] def schurTrial (l : ι) : ℂ :=
  let D := schurDenominator s (b l₀ * a l₀) (d l₀) (fun l => b l * a l) d
  if l = l₀ then a l₀ / D else (d l₀ / D) * (a l / d l)

private theorem schurTrial_off_sum (h₀ : l₀ ∉ s) :
    (∑ l ∈ s, b l * schurTrial s l₀ d b a l) =
      (d l₀ / schurDenominator s (b l₀ * a l₀) (d l₀) (fun l => b l * a l) d) *
        ∑ l ∈ s, (b l * a l) / d l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne : l ≠ l₀ := fun h => h₀ (h ▸ hl)
  rw [schurTrial, ite_eq_right hne, ← mul_div_assoc]
  ring

theorem schurTrial_average (h₀ : l₀ ∉ s)
    (hD : schurDenominator s (b l₀ * a l₀) (d l₀) (fun l => b l * a l) d ≠ 0) :
    let D := schurDenominator s (b l₀ * a l₀) (d l₀) (fun l => b l * a l) d
    (∑ l ∈ insert l₀ s, b l * schurTrial s l₀ d b a l) = 1 - d l₀ / D := by
  intro D
  rw [Finset.sum_insert h₀, schurTrial_off_sum s l₀ d b a h₀]
  simp only [schurTrial]
  change b l₀ * (a l₀ / D) + (d l₀ / D) * (∑ l ∈ s, b l * a l / d l) = 1 - d l₀ / D
  have hD' : D ≠ 0 := hD
  field_simp [hD']
  dsimp [D, schurDenominator]
  ring

theorem schurTrial_dispatch (l : ι) (hd : l ≠ l₀ → d l ≠ 0) :
    let D := schurDenominator s (b l₀ * a l₀) (d l₀) (fun l => b l * a l) d
    d l * schurTrial s l₀ d b a l = (d l₀ / D) * a l := by
  intro D
  by_cases h : l = l₀
  · subst l
    simp [schurTrial, D, div_eq_mul_inv, mul_left_comm, mul_comm]
  · rw [schurTrial, ite_eq_right h]
    change d l * (d l₀ / D * (a l / d l)) = d l₀ / D * a l
    rw [← mul_left_comm (d l₀ / D), mul_div_cancel₀ _ (hd h)]

end Trial

end

end SigmaModel.DriftSchur

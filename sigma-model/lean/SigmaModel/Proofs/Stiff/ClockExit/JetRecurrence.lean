module

public import SigmaModel.Statements.Stiff.ClockSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CompactJetRecurrence, P2:L3020–3030
Choose the weights in order six, four, two. The factor of one half left
by the triangular estimates also covers the change of scale.
-/

public section

namespace SigmaModel
namespace CompactJetRecurrence

private theorem half_rpow_le {t θ p : ℝ} (ht : 0 ≤ t) (hθ : 0 < θ)
    (hθ' : θ ≤ 9 / 8) (hp : 0 ≤ p) (hp' : p ≤ 3) :
    t ^ p / 2 ≤ (t / θ) ^ p := by
  have hpow : θ ^ p ≤ 2 := by
    calc
      θ ^ p ≤ (9 / 8 : ℝ) ^ p := Real.rpow_le_rpow hθ.le hθ' hp
      _ ≤ (9 / 8 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'
      _ ≤ 2 := by rw [Real.rpow_ofNat]; norm_num
  rw [Real.div_rpow ht hθ.le]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht _) (Real.rpow_pos_of_pos hθ _) hpow

private theorem next_power {t p : ℝ} (ht : 0 < t) :
    t * t ^ p = t ^ (1 + p) := by rw [Real.rpow_add ht, Real.rpow_one]

theorem proof : CompactJetRecurrence.Stmt := by
  intro C hC
  let a₆ := 8 * C + 1
  let a₄ := a₆ * (1 + a₆)
  let a₂ := a₆ * (1 + a₄ + a₆)
  have ha₆ : 1 ≤ a₆ := by dsimp [a₆]; linarith
  have ha₆' : 0 < a₆ := zero_lt_one.trans_le ha₆
  have ha₄ : 1 ≤ a₄ := by dsimp [a₄]; nlinarith
  have ha₄' : 0 < a₄ := zero_lt_one.trans_le ha₄
  have ha₂ : 1 ≤ a₂ := by dsimp [a₂]; nlinarith
  have ha₂' : 0 < a₂ := zero_lt_one.trans_le ha₂
  let S := 1 + a₂ + a₄
  let t₀ := min (1 / 2) (1 / (8 * C * S))
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨a₂, a₄, a₆, t₀, ha₂', ha₄', ha₆', by dsimp [t₀]; positivity,
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro t θ e₂ e₄ e₆ e₂' e₄' e₆' ht htt₀ hθ _ hθerr _ _ _ he₂ he₄ he₆
    he₂' he₄' he₆'
  have ht₁ : t ≤ 1 := htt₀.trans ((min_le_left _ _).trans (by norm_num))
  have hsmall : C * t * S ≤ 1 / 8 := by
    have hh := (le_div_iff₀ (show 0 < 8 * C * S by positivity)).mp
      (htt₀.trans (min_le_right _ _))
    linarith only [show t * (8 * C * S) = 8 * (C * t * S) by ring, hh]
  have hsmall' : C * t * (a₂ + a₄) ≤ 1 / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsmall
    dsimp [S]
    linarith
  have hCt : C * t ≤ 1 / 8 := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (show 1 ≤ S by dsimp [S]; linarith)
        (show 0 ≤ C * t by positivity)).trans hsmall
  have hθ' : θ ≤ 9 / 8 := by linarith [(abs_le.mp hθerr).2]
  have hθ₀ : 0 < θ := by linarith
  have hp₃ : t * t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
    rw [next_power ht]; norm_num
  have hp₅ : t * t ^ (3 / 2 : ℝ) = t ^ (5 / 2 : ℝ) := by
    rw [next_power ht]; norm_num
  have hte₆ : t * e₆ ≤ a₆ * t ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ t * (a₆ * t ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left he₆ ht.le
      _ = _ := by rw [← hp₃]; ring
  have hte₄ : t * e₄ ≤ a₄ * t ^ (5 / 2 : ℝ) := by
    calc
      _ ≤ t * (a₄ * t ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left he₄ ht.le
      _ = _ := by rw [← hp₅]; ring
  have htt₆ : t ^ 2 * e₆ ≤ a₆ * t ^ (5 / 2 : ℝ) := by
    calc
      _ = t * (t * e₆) := by ring
      _ ≤ t * (a₆ * t ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hte₆ ht.le
      _ = _ := by rw [← hp₅]; ring
  have h₂ : e₂' ≤ a₂ / 2 * t ^ (5 / 2 : ℝ) := by
    have hweight : C * (a₄ + a₆ + 1) ≤ a₂ / 4 := by dsimp [a₂, a₆]; nlinarith
    have hsum := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add hte₄ htt₆)
      (t ^ (5 / 2 : ℝ))) hC.le
    nlinarith only [he₂', he₂, hsum,
      mul_le_mul_of_nonneg_right hweight (Real.rpow_nonneg ht.le (5 / 2))]
  have h₄ : e₄' ≤ a₄ / 2 * t ^ (3 / 2 : ℝ) := by
    have hlower : C * t * a₂ ≤ 1 / 8 := hsmall'.trans' (by gcongr; linarith)
    have hweight : C * t * a₂ + C * (a₆ + 1) ≤ a₄ / 4 := by
      have h := show C * (a₆ + 1) ≤ a₄ / 8 by dsimp [a₄, a₆]; nlinarith
      linarith
    have hsum := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add he₂ hte₆)
      (t ^ (3 / 2 : ℝ))) hC.le
    rw [← hp₅] at hsum
    nlinarith only [he₄', he₄, hsum,
      mul_le_mul_of_nonneg_right hweight (Real.rpow_nonneg ht.le (3 / 2))]
  have h₆ : e₆' ≤ a₆ / 2 * t ^ (1 / 2 : ℝ) := by
    have hweight : C * t * (a₂ + a₄) + C ≤ a₆ / 4 := by dsimp [a₆]; linarith
    have ht₂ : t * t ≤ t := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ht₁ ht.le
    have he₂low : e₂ ≤ a₂ * (t * t ^ (1 / 2 : ℝ)) := by
      rw [← hp₅, ← hp₃] at he₂
      refine he₂.trans ?_
      exact mul_le_mul_of_nonneg_left
        (by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right ht₂ (Real.rpow_nonneg ht.le (1 / 2))) ha₂'.le
    have hsum := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add he₂low he₄)
      (t ^ (1 / 2 : ℝ))) hC.le
    rw [← hp₃] at hsum
    nlinarith only [he₆', he₆, hsum,
      mul_le_mul_of_nonneg_right hweight (Real.rpow_nonneg ht.le (1 / 2))]
  refine ⟨?_, ?_, ?_⟩
  · exact h₂.trans (by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (half_rpow_le ht.le hθ₀ hθ' (by norm_num) (by norm_num)) ha₂'.le)
  · exact h₄.trans (by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (half_rpow_le ht.le hθ₀ hθ' (by norm_num) (by norm_num)) ha₄'.le)
  · exact h₆.trans (by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (half_rpow_le ht.le hθ₀ hθ' (by norm_num) (by norm_num)) ha₆'.le)

end CompactJetRecurrence
end SigmaModel


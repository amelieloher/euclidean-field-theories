module

public import Phi44Eps.Proofs.S1314.ResponseCoefficient.System
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity

/-!
# Step 1 of the proof of Proposition 14.1

Paper `paper/phi44eps.tex`, lines 5109–5122 (e.therm.step1): the inserted two-point function is `(θ/χ) Ĝ²`, up to an error of second order in `S|p|`.
-/

public section

open Set

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

namespace WaveSystem

variable {X Y V G H a b q k ρ σ ι g γ s s' t' : ℝ → ℝ} {r R P B : ℝ}

private theorem abs_sq_sub {G X B T : ℝ} (hX : 0 < X) (h1 : |G| ≤ X) (h2 : |G - X| ≤ B * T * X) : |(G / X) ^ 2 - 1| ≤ 2 * (B * T) := by
  have e : (G / X) ^ 2 - 1 = (G - X) / X * ((G + X) / X) := by field_simp; ring
  have h3 : |(G - X) / X| ≤ B * T := by rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; exact h2
  have h4 : |(G + X) / X| ≤ 2 := by
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
    have := abs_add_le G X
    rw [abs_of_pos hX] at this
    linarith
  rw [e, abs_mul]
  have := mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
  linarith

/-- The terms of the equation of `e` that remain. -/
private theorem forcing_one {G X Y s s' ρ ι g B T : ℝ} (hX : 0 < X) (hY : 0 < Y) (hg : 0 < g) (hB : 1 ≤ B) (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hι : 0 ≤ ι) (hρ' : ρ ≤ B * g) (hι' : ι ≤ B * g)
    (h1 : |G| ≤ X) (h2 : |G - X| ≤ B * T * X) (h3 : |s| ≤ 2 * ρ * X) (h4 : |s - 2 * ρ * X| ≤ B * T * (g * X)) (h5 : |s' - 2 * ι * Y| ≤ B * T * (g * Y)) :
    |-(1 / 2) * s' - (2 * ρ - ι) * Y * (G / X) ^ 2 + Y * (G / X) * (s / X)| ≤ 10 * B ^ 2 * T * (g * Y) := by
  have hB0 : 0 < B := one_pos.trans_le hB
  have e : -(1 / 2) * s' - (2 * ρ - ι) * Y * (G / X) ^ 2 + Y * (G / X) * (s / X) =
      -(1 / 2) * (s' - 2 * ι * Y) - Y * ((2 * ρ - ι) * ((G / X) ^ 2 - 1)) + Y * ((G - X) / X * (s / X)) + Y * ((s - 2 * ρ * X) / X) := by
    field_simp
    ring
  have a1 : |-(1 / 2) * (s' - 2 * ι * Y)| ≤ B * T * (g * Y) / 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have a2 : |2 * ρ - ι| ≤ 2 * (B * g) := abs_le.2 ⟨by linarith [mul_pos hB0 hg], by linarith⟩
  have a3 : |Y * ((2 * ρ - ι) * ((G / X) ^ 2 - 1))| ≤ Y * (2 * (B * g) * (2 * (B * T))) := by
    rw [abs_mul, abs_of_pos hY, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a2 (abs_sq_sub hX h1 h2) (abs_nonneg _) (by positivity)) hY.le
  have a4 : |Y * ((G - X) / X * (s / X))| ≤ Y * (B * T * (2 * (B * g))) := by
    rw [abs_mul, abs_of_pos hY, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)) hY.le
    · rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; exact h2
    · rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
      exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hX.le)
  have a5 : |Y * ((s - 2 * ρ * X) / X)| ≤ Y * (B * T * g) := by
    rw [abs_mul, abs_of_pos hY]
    refine mul_le_mul_of_nonneg_left ?_ hY.le
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a1 a3)) a4)) a5).trans ?_)
  have h6 : B * (T * (g * Y)) ≤ B ^ 2 * (T * (g * Y)) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h7 : 0 ≤ B ^ 2 * (T * (g * Y)) := by positivity
  linarith

/-- **Step 1** (e.therm.step1): `|H - (Y/X²) G²| ≤ C (S|p|)² (g_S + r/S) Y`. -/
theorem step_one (h : WaveSystem X Y V G H a b q k ρ σ ι g γ s s' t' r R P B) (hrR : r ≤ R) :
    ∀ S ∈ Icc r R, |H S - Y S * (G S / X S) ^ 2| ≤ 10 * B ^ 2 * P ^ 2 * (S ^ 2 * g S + S * r) * Y S := by
  have hB0 : 0 < B := one_pos.trans_le h.hB
  have hS0 (S : ℝ) (hS : S ∈ Icc r R) : 0 < S := h.hr.trans_le hS.1
  have hr₀ : r ∈ Icc r R := ⟨le_rfl, hrR⟩
  rcases h.hP.eq_or_lt with hP | hP
  · intro S hS
    obtain ⟨hX, hY, -⟩ := h.pos S hS
    have h1 := (h.bG S hS).2
    have h2 := (h.bH S hS).2
    rw [← hP, mul_zero, zero_pow two_ne_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at h1 h2
    rw [h1, h2, div_self hX.ne', ← hP]
    simp
  refine abs_le_barrier (c := fun S => 2 * (q S * k S * G S)) (E := fun S => -(1 / 2) * s' S - (2 * ρ S - ι S) * Y S * (G S / X S) ^ 2 + Y S * (G S / X S) * (s S / X S))
    (h' := fun S => 10 * B ^ 2 * P ^ 2 * ((2 + γ S) * (S ^ 2 * g S) + S * r + (2 * (q S * X S) - ι S) * (S ^ 2 * g S + S * r)) * Y S) h.hr (fun S hS => ?_) (fun S hS => ?_) ?_ fun S hS => ?_
  · have hX := (h.pos S hS).1
    have h1 := (h.dH S hS).sub (HasDerivAt.mul (h.dY S hS) ((HasDerivAt.div (h.dG S hS) (h.dX S hS) hX.ne').pow 2))
    refine h1.congr_deriv ?_
    have := (hS0 S hS).ne'
    simp only [Pi.div_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp
    ring
  · have hS1 := (hS0 S hS).ne'
    have h1 := ((((hasDerivAt_pow 2 S).mul (h.dg S hS)).add ((hasDerivAt_id S).mul_const r)).const_mul (10 * B ^ 2 * P ^ 2)).mul (h.dY S hS)
    refine h1.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, id]
    field_simp
    push_cast
    ring
  · obtain ⟨hX, hY, -, hg, -⟩ := h.pos r hr₀
    have h1 := abs_sq_sub hX (h.bG r hr₀).1 (h.bG r hr₀).2
    have h2 : |H r - Y r * (G r / X r) ^ 2| ≤ 3 * (B * (r * P) ^ 2 * Y r) := by
      rw [show H r - Y r * (G r / X r) ^ 2 = (H r - Y r) - Y r * ((G r / X r) ^ 2 - 1) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hY]
      have := mul_le_mul_of_nonneg_left h1 hY.le
      linarith [(h.bH r hr₀).2]
    refine h2.trans ?_
    have h3 : B * (P ^ 2 * r ^ 2 * Y r) ≤ B ^ 2 * (P ^ 2 * r ^ 2 * Y r) := mul_le_mul_of_nonneg_right (by nlinarith [h.hB]) (by positivity)
    have h4 : 0 ≤ B ^ 2 * (P ^ 2 * (r ^ 2 * g r) * Y r) := by positivity
    have h5 : 0 ≤ B ^ 2 * (P ^ 2 * r ^ 2 * Y r) := by positivity
    linarith
  · obtain ⟨hX, hY, -, hg, hq⟩ := h.pos S hS
    obtain ⟨hρ, -, -, hι, hι4⟩ := h.loops S hS
    obtain ⟨hρ', -, hι'⟩ := h.small S hS
    have hS1 := hS0 S hS
    have h1 := forcing_one hX hY hg h.hB (sq_nonneg (S * P)) hρ hι hρ' hι' (h.bG S hS).1 (h.bG S hS).2 (h.bs S hS).1 (h.bs S hS).2 (h.bs' S hS)
    have h2 : k S * G S ≤ X S := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul (h.symbol S hS).1 (h.bG S hS).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hU : 0 < 10 * B ^ 2 * P ^ 2 * (S ^ 2 * g S + S * r) * Y S := by have := h.hr; positivity
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hq.le) hU.le
    have h4 := (abs_le.1 (h.rate S hS)).1
    have h5 : 0 ≤ (γ S + 1 / 8) * (10 * B ^ 2 * P ^ 2 * (S ^ 2 * g S) * Y S) := mul_nonneg (by linarith) (by positivity)
    have h6 : 0 ≤ (1 / 4 - ι S) * (10 * B ^ 2 * P ^ 2 * (S ^ 2 * g S + S * r) * Y S) := mul_nonneg (by linarith) hU.le
    have h7 : 0 < 10 * B ^ 2 * P ^ 2 * (S * r) * Y S := by have := h.hr; positivity
    have h8 : 0 < 10 * B ^ 2 * P ^ 2 * (S ^ 2 * g S) * Y S := by positivity
    linarith

end WaveSystem

end Phi44Eps.Proofs.ResponseWave

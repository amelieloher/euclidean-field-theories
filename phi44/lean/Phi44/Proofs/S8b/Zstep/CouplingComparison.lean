module

public import Phi44.Statements.S8a.Step
import Mathlib.Tactic.Linarith

/-! # Comparison of the adjacent quartic couplings (paper lines 2076–2080) -/

namespace Phi44.Proofs

/-- On the window, the quadratic correction and the error in the expansion
of the next coupling are small relative to the present coupling. -/
public theorem zstep_coupling_compare {g x y β a A B D : ℝ}
    (hx : 0 < x) (hxg : x ≤ 2 * g) (ha : 0 ≤ a) (haA : a ≤ A * x)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hβ : |β| ≤ B)
    (hg : 2 * g ≤ 1) (hsmall : (B + D * (1 + A)) * (2 * g) ≤ 1 / 2)
    (hstep : |y - (x - β * x ^ 2)| ≤ D * (x ^ 3 + a * x)) :
    x / 2 ≤ y ∧ y ≤ 3 * x / 2 := by
  have hx₁ := hxg.trans hg
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (ha.trans haA) hx
  have hpoly : x ^ 3 + a * x ≤ (1 + A) * x ^ 2 := by
    have hc := mul_le_mul_of_nonneg_right hx₁ (sq_nonneg x)
    have hax := mul_le_mul_of_nonneg_right haA hx.le
    nlinarith only [hc, hax]
  have hdiff : |y - x| ≤ (B + D * (1 + A)) * x ^ 2 := by
    have he : y - x = (y - (x - β * x ^ 2)) - β * x ^ 2 := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    have h₁ := mul_le_mul_of_nonneg_left hpoly hD
    have h₂ := mul_le_mul_of_nonneg_right hβ (sq_nonneg x)
    nlinarith only [hstep, h₁, h₂]
  have hcoef : 0 ≤ B + D * (1 + A) :=
    add_nonneg hB (mul_nonneg hD (by linarith))
  have hrel := (mul_le_mul_of_nonneg_left hxg hcoef).trans hsmall
  have hbound := mul_le_mul_of_nonneg_right hrel hx.le
  have hdist : |y - x| ≤ x / 2 := by
    nlinarith only [hdiff, hbound]
  obtain ⟨hl, hu⟩ := abs_le.mp hdist
  constructor <;> linarith only [hl, hu]

end Phi44.Proofs

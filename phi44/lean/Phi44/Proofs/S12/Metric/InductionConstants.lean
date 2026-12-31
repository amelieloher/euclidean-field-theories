module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Constant selection in the transfer induction

In paper line 3968 the Gaussian prefactor is made small by the choice
of blocking factor. The prefactor of the field derivative and its
small-coupling term are absorbed only after choosing the induction
constant. The mean error costs two powers of the coupling.
-/

namespace Phi44.Proofs

/-- Absorb the three derivative contributions in the order of paper
line 3968. The adjacent-level comparison is applied last. -/
public theorem metric_derivative_absorb {b C₀ C C₁ gj gj' : ℝ}
    (hb : 0 < b) (hC₁ : 0 < C₁)
    (hgj : 0 ≤ gj) (hgauss : 8 * C₀ ≤ b) (hlarge : 16 * C ≤ C₁)
    (hsmall : 4 * C * gj ≤ 1) (hstep : gj ≤ 2 * gj') :
    C₀ / b * (C₁ ^ 2 * gj) +
      C * gj * (2 * C₁ + C₁ ^ 2 * gj) ≤ C₁ ^ 2 * gj' := by
  have ha : C₀ / b ≤ 1 / 8 := (div_le_iff₀ hb).mpr (by linarith only [hgauss])
  have h₁ := mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg C₁) hgj)
  have h₂ := mul_le_mul_of_nonneg_right hlarge (mul_nonneg hC₁.le hgj)
  have h₃ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (sq_nonneg C₁) hgj)
  have h₄ := mul_le_mul_of_nonneg_left hstep (sq_nonneg C₁)
  nlinarith only [h₁, h₂, h₃, h₄]

/-- A bound of shape `(A + B C₁ + C C₁²)g²` fits into the
accumulated mean error at line 3973. -/
public theorem metric_mean_absorb {A B C C₁ g : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC₁ : 1 ≤ C₁) (hfit : A + B + C ≤ C₁) :
    (A + B * C₁ + C * C₁ ^ 2) * g ^ 2 ≤ C₁ ^ 3 * g ^ 2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hc : 0 ≤ C₁ := zero_le_one.trans hC₁
  have h₂ : C₁ ≤ C₁ ^ 2 := by
    simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right hC₁ hc
  have h₃ : 1 ≤ C₁ ^ 2 := hC₁.trans h₂
  have h₄ := mul_le_mul_of_nonneg_left h₃ hA
  have h₅ := mul_le_mul_of_nonneg_left h₂ hB
  have h₆ := mul_le_mul_of_nonneg_right hfit (sq_nonneg C₁)
  nlinarith only [h₄, h₅, h₆]

/-- The tuned adjacent coupling comparison at small enough coupling
implies the inequality needed in the derivative induction. -/
public theorem metric_adjacent_coupling {C g g' : ℝ} (hg : 0 < g)
    (hsmall : C * g ≤ 1 / 2) (h : |g' / g - 1| ≤ C * g) : g ≤ 2 * g' := by
  have hl := (abs_le.mp h).1
  have hh : 1 / 2 ≤ g' / g := by linarith only [hl, hsmall]
  have h₁ := (le_div_iff₀ hg).mp hh
  linarith only [h₁]

end Phi44.Proofs

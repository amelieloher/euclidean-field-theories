module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.Quadratic

/-!
# Small bare coupling in the one-step window

The eventual threshold for the bare coupling gives the inequalities
used to absorb the interpolation error and to enter the fitted regime.
-/

namespace Phi44.Proofs

variable {g gm CAe CB CH ε K' A a : ℝ}

/-- The window converts smallness of the bare coupling into the
smallness conditions on the input coupling. -/
public theorem stepA_window_small (hg : 0 < gm) (hgm : gm ≤ 2 * g)
    (hCAe : 0 < CAe) (hCB : 0 ≤ CB) (hCH : 0 < CH)
    (hK'₁ : 1 ≤ K') (hKA : 2 * CAe * A ≤ K') (hag : a ≤ A * gm) :
    let g₀ := min (1 / (4 * (1 + CAe))) (min (1 / (2 * K')) (ε / (2 * (1 + CB + CH))))
    g ≤ g₀ → gm ≤ 1 ∧ (1 + CB + CH) * gm ≤ ε ∧ K' * gm^2 ≤ gm ∧
      CAe * (K' * gm^3 + a * gm) ≤ K' * gm^2 := by
  intro g₀ hgg
  have hK'₀ : 0 < K' := zero_lt_one.trans_le hK'₁
  have hgK : K' * gm ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 2 * K' by positivity)).mp
      (hgg.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [hh, mul_le_mul_of_nonneg_left hgm hK'₀.le]
  have hgm1 : gm ≤ 1 := (le_mul_of_one_le_left hg.le hK'₁).trans hgK
  have hgD : 2 * CAe * gm ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (1 + CAe) by positivity)).mp (hgg.trans (min_le_left _ _))
    nlinarith only [hh, mul_le_mul_of_nonneg_left hgm (show 0 ≤ 2 * CAe by positivity), hg]
  have hsmallFit : (1 + CB + CH) * gm ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < 2 * (1 + CB + CH) by positivity)).mp
      (hgg.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh, mul_le_mul_of_nonneg_left hgm (show 0 ≤ 1 + CB + CH by positivity)]
  have hKg : K' * gm^2 ≤ gm := by
    have hh := mul_le_mul_of_nonneg_right hgK hg.le
    nlinarith only [hh]
  have hEsmall := stepA_error_absorb hCAe.le hK'₀.le hg.le hag hKA hgD
  exact ⟨hgm1, hsmallFit, hKg, hEsmall⟩

/-- The nonpolynomial remainder has the regularity of the input energy. -/
public theorem stepA_stepVr_smooth {b m N : ℕ} [NeZero b] [NeZero N] {ν t r gm : ℝ}
    {H : TorusField N → ℝ} (hH : ContDiff ℝ 8 H) :
    ContDiff ℝ 8 (stepVr b m N ν t r gm H) := by
  have hP : ContDiff ℝ 8 (quarticPart b m N ν t gm) := by
    unfold quarticPart
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hmass : ContDiff ℝ 8 (fun φ => ν * r * massQuad b m N ν t φ) :=
    ((stepA_quad_smooth (refInvDerivT b m N ν t)).of_le (by simp)).const_smul (ν * r)
  have hquad : ContDiff ℝ 8 (refQuad b m N ν t) := (stepA_quad_smooth _).of_le (by simp)
  exact (((hH.sub hmass).sub contDiff_const).sub hquad).sub hP

end Phi44.Proofs

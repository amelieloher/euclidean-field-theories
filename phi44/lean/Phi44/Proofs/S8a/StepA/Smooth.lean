module

public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.Foundations.Fnd.Cumul.Laplace
import Phi44.Proofs.S7b.Calc.Image

/-!
# Smoothness of the step from its slices

Finite slice normalizations at every coarse field supply all exponential
moments of the block coordinates. Apply the log-Laplace formula for the
renormalized energy (paper lines 284 and 1865–1869).
-/

open MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- The density conclusion of the interpolated step at its final
parameter suffices for smoothness in the coarse field. -/
public theorem stepA_rgStep_smooth {H : TorusField (b * N) → ℝ}
    (hD : ∀ z : TorusField N, HasGibbsDensity (conditionalPotential b H z)) :
    ContDiff ℝ ∞ (rgStep b N H) := by
  let Y := calcBlockCoordinate b N
  let μ := conditionalLaw b H (0 : TorusField N)
  have hμ : IsProbabilityMeasure μ := (hD 0).isProbabilityMeasure
  have hexp (z : TorusField N) :
      Integrable (fun x => Real.exp (∑ j, z j * Y j x)) μ := by
    change Integrable (fun x => Real.exp (∑ j, z j * Y j x))
      (volume.tilted fun x => -conditionalPotential b H 0 x)
    rw [integrable_tilted_iff (hD 0).1]
    have hEq : (fun x => Real.exp (-conditionalPotential b H 0 x) •
        Real.exp (∑ j, z j * Y j x)) =
        fun x => Real.exp (calcQuadratic z) * Real.exp (-conditionalPotential b H z x) := by
      funext x
      rw [smul_eq_mul, ← Real.exp_add, ← Real.exp_add, calcConditional_expand H z x]
      dsimp only [Y]
      ring_nf
    exact hEq.symm ▸ (hD z).1.const_mul _
  have hY (a : ℝ) : Integrable (fun x => Real.exp (a * ∑ j, |Y j x|)) μ := by
    classical
    let s (σ : TorusSite N → Bool) : TorusField N := fun j => if σ j then max a 0 else -max a 0
    have hi : Integrable (fun x => ∑ σ : TorusSite N → Bool,
        Real.exp (∑ j, s σ j * Y j x)) μ := integrable_finsetSum _ (fun σ _ => hexp (s σ))
    refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    let σ : TorusSite N → Bool := fun j => decide (0 ≤ Y j x)
    have hσ (j : TorusSite N) : s σ j * Y j x = max a 0 * |Y j x| := by
      by_cases hx : 0 ≤ Y j x
      · simp [s, σ, hx, abs_of_nonneg hx]
      · simp [s, σ, hx, abs_of_neg (lt_of_not_ge hx)]
    calc
      _ ≤ Real.exp (max a 0 * ∑ j, |Y j x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_nonneg fun _ _ => abs_nonneg _))
      _ = Real.exp (∑ j, s σ j * Y j x) := by simp only [hσ, mul_sum]
      _ ≤ _ := single_le_sum (f := fun τ => Real.exp (∑ j, s τ j * Y j x))
        (fun _ _ => Real.exp_nonneg _) (mem_univ σ)
  obtain ⟨hpos, hK, _⟩ := logLaplaceCumulant _ _ μ (fun j x => Y j x) (NeZero.ne _)
    (fun j => (Y j).continuous.measurable) hY
  let K := fun z : TorusField N => Real.log (∫ x, Real.exp (∑ j, z j * Y j x) ∂μ)
  let C := Real.log (∫ x, Real.exp (-conditionalPotential b H 0 x))
  have hQ : ContDiff ℝ ∞ (calcQuadratic (J := TorusSite N)) := by
    unfold calcQuadratic
    fun_prop
  have hdomain : StepDomain b N H := (stepDomain_iff_hasGibbsDensity b H).2 hD
  have hstep : rgStep b N H = fun z => calcQuadratic z - (K z + C) := by
    funext z
    have hInt : (∫ x, Real.exp (-conditionalPotential b H z x)) =
        Real.exp (-calcQuadratic z) * ((∫ x, Real.exp (∑ j, z j * Y j x) ∂μ) *
          (∫ x, Real.exp (-conditionalPotential b H 0 x))) := by
      have ht := integral_exp_tilted (μ := volume) (fun x => -conditionalPotential b H 0 x)
        (fun x => ∑ j, z j * Y j x)
      change (∫ x, Real.exp (∑ j, z j * Y j x) ∂μ) = _ at ht
      rw [ht, div_mul_cancel₀ _ (hD 0).2.ne', ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← Real.exp_add, Pi.add_apply]
      congr 1
      rw [calcConditional_expand H z x]
      dsimp only [Y]
      ring
    rw [rgStep_eq b H hdomain z, hInt,
      Real.log_mul (Real.exp_pos _).ne' (mul_pos (hpos z).2 (hD 0).2).ne',
      Real.log_mul (hpos z).2.ne' (hD 0).2.ne', Real.log_exp]
    dsimp only [K, C]
    ring
  rw [hstep]
  exact hQ.sub (hK.add contDiff_const)

end Phi44.Proofs

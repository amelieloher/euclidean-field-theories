module

public import SigmaModel.Proofs.Gap.RatioUpgrade.Density
public import SigmaModel.Proofs.Gap.MixedInfluence.Domination
import SigmaModel.Proofs.Gap.GoodRing.SideRatio
import Mathlib.Tactic.Linarith

/-!
# Common mass from a bounded log ratio (P2:L6076)

Two conditional densities with a common unconditional density have a uniform matching bound.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapOverlapStrip

open Gap GapRatioUpgrade

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C K : ℝ}

/-- A common bound on the conditional-to-unconditional log ratios controls the variation
for every two prescriptions of the same sites. -/
theorem tv_le_of_logRatio (h : DensityFacts v C) (hK : 0 ≤ K)
    {S P : v.Sites} (hSP : Disjoint S P)
    (hr : ∀ z, |v.logRatio S P z| ≤ K) (q q' : v.Array) :
    Bg.tv (marginal (v.given P q) S) (marginal (v.given P q') S) ≤
      ENNReal.ofReal (1 - Real.exp (-(2*K))) := by
  obtain ⟨hp, hm⟩ := h.marginal_given S P hSP q
  obtain ⟨hp', hm'⟩ := h.marginal_given S P hSP q'
  have prob (z : v.Array) : IsProbabilityMeasure (marginal (v.given P z) S) :=
    (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict S).aemeasurable).2
      (h.marginal_given S P hSP z).1
  have := prob q
  have := prob q'
  refine GapMixedInfluence.tv_le_of_ofReal_mul_le _ _ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)) ?_
  intro A hA
  have hd (z : v.Array) :
      v.conditionalDensity S P z = Real.exp (v.logRatio S P z) * v.density S z :=
    (eq_div_iff (h.density_pos S z).ne').mp (h.exp_ratio S P z) |>.symm
  have hpoint (s : S → X) :
      Real.exp (-(2*K)) * v.conditionalDensity S P (fill S q' s) ≤
        v.conditionalDensity S P (fill S q s) := by
    rw [hd, hd, show v.density S (fill S q' s) = v.density S (fill S q s) from
      density_congr fun x hx => by simp [fill, hx], ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hr (fill S q' s))).2,
        (abs_le.mp (hr (fill S q s))).1])) (h.density_pos _ _).le
  rw [hm, hm', withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_const_mul]
  · exact lintegral_mono fun s => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (hpoint s)
  · exact (h.measurable_conditional S P hSP).comp (measurable_fill S q') |>.ennreal_ofReal

end SigmaModel.GapOverlapStrip

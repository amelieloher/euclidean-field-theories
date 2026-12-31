module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.TailsHeight.HeightSurvival
import KPZ.Proofs.Sec08.TailsHeight.FromMax
import KPZ.Proofs.Sec08.TailsHeight.Distribution
import KPZ.Proofs.Sec08.TailsHeight.SmoothedLaw
import KPZ.Proofs.Sec08.TailsHeight.Quantitative
import KPZ.Proofs.Sec08.TailsHeight.ZeroMiddle
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Lemma 8.2, second part

The survival function of the two-ended height plus independent exponential
noise is log-concave. The fluctuations have exponential moments and interval
concentration on the scale of one plus the standard deviation.
Source: Steps 3 and 4 of the proof of Lemma 8.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The two-ended height has the survival and fluctuation bounds of Lemma 8.2. -/
public theorem concavityTails_partHeight_of (h : ConcavityTails.partMax.Stmt) :
    ConcavityTails.partHeight.Stmt := by
  refine ⟨TailsHeight.heightTailConstant, TailsHeight.heightTailExponent,
    by unfold TailsHeight.heightTailConstant; positivity,
    by unfold TailsHeight.heightTailExponent; positivity, ?_⟩
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst x y
  rcases hst.eq_or_lt with he | hst
  · subst t
    exact TailsHeight.height_bounds_zero_middle η hd hv.le hdl P ξ hξ.toIsWhiteNoise s x y (by
      unfold TailsHeight.heightTailConstant
      have hh := Real.exp_pos 1
      linarith only [hh])
  · let F := twoEndedHeight η d v ξ s t x y
    have hF : Measurable F :=
      (Foundations.twoEndedConvex η d v l hd hv.le hdl Ω P ξ hξ.toIsWhiteNoise s t hst.le).2.1 x y
    have hFp : MemLp F 2 P := Foundations.twoEndedIntegrable η d v l hd hv.le hdl
      Ω P ξ hξ.toIsWhiteNoise s t hst.le x y 2 (by simp)
    obtain ⟨hpos, hGc, hcont⟩ := TailsHeight.height_cdf_of_partMax h η hd hv hdl P ξ hξ hst x y
    have hG := TailsHeight.concaveOn_log_smooth_cdf P hF hpos hGc
    have hS := TailsHeight.height_survival_concave η hd hv.le hdl P ξ hξ.toIsWhiteNoise hst x y
    obtain ⟨m, k, hk, hk₂, ht, hI⟩ := TailsHeight.smoothed_median_data P hF hpos hcont hG hS
    refine ⟨hS, ?_⟩
    have hA : twoEndedGrowthSize η d v P ξ (t - s) = 1 + Real.sqrt (variance F P) := by
      rw [twoEndedGrowthSize, KPZ.twoEndedHeight_variance_origin η hd hv.le hdl hξ.toIsWhiteNoise
        hst.le x y]
    rw [hA]
    exact TailsHeight.height_quantitative P hF hFp m k hk hk₂ ht hI

end KPZ

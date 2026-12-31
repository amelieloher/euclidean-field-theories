module

public import KPZ.Statements.Strong.Clauses.Meeting
import KPZ.Proofs.Strong.Clauses.MeetingCore
import KPZ.Proofs.Strong.TheoremC
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.StrongLimitDisjointPathProbabilityLeSqHolds
import KPZ.Proofs.Closed.StrongLimitWindowBoundsHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Closed.StrongLimitMaxCompositionAllTimesHolds

/-! # Paper 2, Lemma 9.4 (a meeting interval), with the level in `[z₀, z₀⁸]`, without hypotheses -/

namespace KPZ.Strong

/-- **Lemma 9.4 of paper 2**, in the growth-bound form of Lemma 11.10 of the original paper. -/
public theorem meetingIntervalGrowth : MeetingIntervalGrowth.Stmt :=
  meetingIntervalGrowth_of strong_limit_disjoint_path_probability_le_sq_holds
    strong_limit_window_bounds_holds strong_limit_rescale_and_moments_holds
    strong_limit_max_composition_all_times_holds

/-- **Lemma 9.4 of paper 2**, for strong limits in a window `𝔉_±(Cw)`. -/
public theorem meetingIntervalWindow : MeetingIntervalWindow.Stmt := by
  intro η Cw hCw α ζ hα hζ hζ'
  obtain ⟨δ, cStar, G, hG⟩ :=
    KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  exact meetingIntervalGrowth η Cw δ cStar G α ζ hCw hG hα hζ hζ'

/-- **Lemma 9.4 of paper 2**, in units of `R_*`. -/
public theorem meetingInterval : MeetingInterval.Stmt := by
  intro η V _ α ζ hα hζ hζ'
  obtain ⟨C, hC, h⟩ := meetingIntervalWindow η (max V 1) (le_max_right _ _) α ζ hα hζ hζ'
  refine ⟨C, hC, fun z₀ hz₀ => ?_⟩
  obtain ⟨c, hc, hP⟩ := h z₀ hz₀
  exact ⟨c, hc, fun Ω _ P _ Z hz => hP Ω P Z (isStrongLimit_of_star hz)⟩

end KPZ.Strong

module

public import KPZ.Statements.Strong.Lemmas.Families
import KPZ.Proofs.Strong.Lemmas.FamiliesCore
import KPZ.Proofs.Strong.TheoremC
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.StrongLimitSlowMaximizersHolds
import KPZ.Proofs.Closed.StrongLimitNoGoodScaleTailHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Closed.StrongLimitMaxCompositionAllTimesHolds

/-! # Paper 2, Lemma 10.3 (attraction on a large event), without hypotheses -/

open MeasureTheory

namespace KPZ.Strong

/-- **Lemma 10.3 of paper 2**, for strong limits in a window `𝔉_±(Cw)`. -/
public theorem attractionOnLargeEventWindow : AttractionOnLargeEventWindow.Stmt := by
  intro η Cw hCw k hk
  obtain ⟨δ, cStar, G, hG⟩ :=
    KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  exact attractionOnLargeEventWindow_of strong_limit_slow_maximizers_holds
    strong_limit_no_good_scale_tail_holds strong_limit_rescale_and_moments_holds
    strong_limit_max_composition_all_times_holds hCw hG k hk

/-- **Lemma 10.3 of paper 2**, for the strong limits of paper 2 (units of `R_*`, `v ≤ V`). -/
public theorem attractionOnLargeEvent : AttractionOnLargeEvent.Stmt := by
  intro η V _ k hk
  obtain ⟨C, c, hC, hc, h⟩ := attractionOnLargeEventWindow η (max V 1) (le_max_right _ _) k hk
  exact ⟨C, c, hC, hc, fun Ω _ P _ Z hz => h Ω P Z (isStrongLimit_of_star hz)⟩

end KPZ.Strong

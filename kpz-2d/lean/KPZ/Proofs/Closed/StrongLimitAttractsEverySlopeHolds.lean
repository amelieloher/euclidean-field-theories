module

public import KPZ.Statements.Sec11.TheoremC
import KPZ.Proofs.Closed.StrongLimitAttractsMovingHeightsHolds
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Closed.StrongLimitHeightReconstructionHolds
import KPZ.Proofs.Closed.StrongLimitMaxCompositionAllTimesHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Sec11.Slopes

/-!
# `KPZ.strong_limit_attracts_every_slope_holds`

The conditional proof `KPZ.strong_limit_attracts_every_slope_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_attracts_every_slope.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_attracts_every_slope_holds : KPZ.strong_limit_attracts_every_slope.Stmt :=
  KPZ.strong_limit_attracts_every_slope_holds_of
    KPZ.strong_limit_attracts_moving_heights_holds
    KPZ.strong_limit_height_reconstruction_holds
    KPZ.strong_limit_rescale_and_moments_holds
    KPZ.strong_limit_exists_and_fixed_time_properties_holds
    KPZ.strong_limit_max_composition_all_times_holds

end

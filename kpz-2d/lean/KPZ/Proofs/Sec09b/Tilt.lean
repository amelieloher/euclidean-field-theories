module

public import KPZ.Statements.Sec09b.Tilt
public import KPZ.Statements.Sec09b.Partition
public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Sec09b.Tilt.Tails
import KPZ.Proofs.Sec09b.Tilt.Moments
import KPZ.Proofs.Sec09b.Tilt.CentredRatio

/-!
# One interval seen from the others

The proof of Lemma 9.20. The two removal windows give
the centred log-ratio and sampled-path comparisons. The prior and posterior
give the negative and positive moments of the tilt.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 9.20, from partition displacement and the mean and high values. -/
public theorem intervalTilt_bounds_of (h1 : KPZ.PartitionDisplacement.Stmt)
    (h2 : KPZ.MeanAndHighValues.Stmt) : KPZ.IntervalTilt.Stmt := by
  intro η C₀ hC₀
  obtain ⟨C, c, _, hc, htail⟩ := TiltProof.interval_tails h1 η C₀ hC₀
  obtain ⟨B, hB, hmoment⟩ := TiltProof.interval_moments h1 h2 η C₀ hC₀
  obtain ⟨K, hK, hcentre⟩ := TiltProof.centred_interval_bound η C₀ hC₀
  refine ⟨C, c, hc, fun p => K p + B p, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs n hn t A γ F V Pbar
  refine ⟨?_, fun z hz => htail Ω P ξ hξ d v hw s hs n hn z hz⟩
  intro p hp
  obtain ⟨hV, hsum⟩ := hmoment Ω P ξ hξ d v hw s hs n hn p hp
  refine ⟨fun j hj => ?_, hV, ?_⟩
  · exact (hcentre Ω P ξ hξ d v hw.toWindow s hs n j hj γ p hp (hV j hj)).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hB p)))
  · exact hsum.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hK p))
        (Real.rpow_nonneg (by unfold twoEndedGrowthSize; positivity) _))
      (Nat.cast_nonneg n))

end KPZ

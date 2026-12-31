module

public import Phi44Eps.Proofs.S1112.Rate.MeanPair
public import Phi44Eps.Proofs.S1112.Rate.Pair

/-!
# Pointwise comparison against a common smooth source

The envelope of paper line 4064 for a pair of finite lengths.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

theorem point_log_error {ε R S a : ℝ} {g : ℝ≥0∞}
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hw : CriticalObjectsWellDefined ε g)
    {f h : Space → ℝ} (hf : IsC2Test a f) (ha : 1 ≤ a) (hh : IsC2Source h)
    {k k' : Field} (hk : IsSource k) (hk' : IsSource k')
    {C d e : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hRateR : ∀ h : Space → ℝ, IsC2Source h →
      |runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * d * (1 + c2Amplitude h 0) ^ 80)
    (hRateS : ∀ h : Space → ℝ, IsC2Source h →
      |runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * e * (1 + c2Amplitude h 0) ^ 80) :
    ENNReal.ofReal |conditionalLog ε g R f k - conditionalLog ε g S f k'| ≤
      observationError ε g R a f k h + observationError ε g S a f k' h +
        ENNReal.ofReal (a * C * (d + e) * (1 + a + c2Amplitude h 0) ^ 80) := by
  refine conditional_log_pair_le hε hgb hR hS hw hf hh hk hk' (fun t ht => ?_)
  have hh' := (shift_source hh hf (zero_le_one.trans ha) (by rw [abs_of_nonneg ht.1]; exact ht.2)).1
  exact ENNReal.ofReal_le_ofReal (smooth_pair_error hf ha hR hS hC hd he hh ht (hRateR _ hh') (hRateS _ hh'))

end Phi44Eps.Proofs.AverageRates

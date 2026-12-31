module

public import KPZ.Statements.Sec06.MeasurementEnergies
public import KPZ.Statements.Sec05.HelfferSjostrand
import KPZ.Proofs.Sec05.HelfferSjostrand.SmoothedHeight
import KPZ.Proofs.Sec06.Measurements.Readouts
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The derivative energies in the variance and noise measurements

Apply (2.5) from Proposition 5.1 to the point and spatially averaged smoothed heights in (2.8)
and (2.9). The conditional variance supplies an integrable representative of the energy integral
over observation times and stationary heights.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.HelfferSjostrand.Measurements

/-- The observation time in (2.8) and (2.9) is positive almost surely. -/
private theorem observationTime_ae_pos : ∀ᵐ t ∂observationTimeLaw, 0 < t := by
  rw [observationTimeLaw, ae_add_measure_iff]
  constructor
  · apply (Measure.ae_mono' (withDensity_absolutelyContinuous _ _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ht.1
  · rw [ae_iff]
    change (ENNReal.ofReal (Real.exp (-1)) • Measure.dirac (1 : ℝ)) (Ioi 0)ᶜ = 0
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_Ioi.compl)]
    norm_num

private theorem energy_ae_eq_variance {l : ℝ≥0∞} {μ : Measure Height} [IsFiniteMeasure μ]
    {E V : ℝ → Height → ℝ} (hμ : ∀ᵐ g : Height ∂μ, IsPeriodic l g)
    (he : ∀ g : Height, IsPeriodic l g → ∀ t, 0 < t → V t g = E t g) :
    (fun p : ℝ × Height => V p.1 p.2) =ᵐ[observationTimeLaw.prod μ]
      (fun p => E p.1 p.2) := by
  have ht := observationTime_ae_pos
  have hper : ∀ᵐ p ∂observationTimeLaw.prod μ, 0 < p.1 ∧ IsPeriodic l p.2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
    · exact (measurableSet_Ioi.preimage measurable_fst).inter
        ((Foundations.Tools.measurableSet_isPeriodic l).preimage measurable_snd)
    · filter_upwards [ht] with t hp
      exact hμ.mono fun _ hg => ⟨hp, hg⟩
  exact hper.mono fun p hp => he p.2 hp.2 p.1 hp.1

private theorem integral_energy_eq {l : ℝ≥0∞} {μ : Measure Height} {E V : ℝ → Height → ℝ}
    (hμ : ∀ᵐ g : Height ∂μ, IsPeriodic l g)
    (he : ∀ g : Height, IsPeriodic l g → ∀ t, 0 < t → V t g = E t g) :
    (∫ t, ∫ g, V t g ∂μ ∂observationTimeLaw) =
      ∫ t, ∫ g, E t g ∂μ ∂observationTimeLaw := by
  apply integral_congr_ae
  filter_upwards [observationTime_ae_pos] with t ht
  exact integral_congr_ae (hμ.mono fun g hg => he g hg t ht)

end KPZ.HelfferSjostrand.Measurements

namespace KPZ

open HelfferSjostrand.Measurements

/-- The variance and noise measurements (2.8) and (2.9) are normalised averages of
the energy in (2.5). -/
public theorem varianceNoiseEqEnergy_of (h : FieldAtFixedParameters.partEnergy.Stmt) :
    VarianceNoiseEqEnergy.Stmt := by
  intro η d v l hd hd₁ hv hl₁ hlt μ hμ Ω mΩ P hP ξ hξ Φ₁ Φ₂ energy
  have := hμ.1
  have hl := zero_lt_one.trans_le hl₁
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd₁).trans_eq ENNReal.ofReal_one).trans hl₁
  have hper : ∀ᵐ g : Height ∂μ, IsPeriodic l g := hμ.2.1.mono fun _ hg => hg.1
  have hp := smoothedHeightDerivative l hl hlt 0 1 one_pos
  have hc := cellMeanSmoothedHeight_smooth hl hlt (s := 1) one_pos
  have e₁ := h η d v l hd hv.le hdl hlt Ω P ξ hξ Φ₁ hp.1 ⟨1, hp.2.1⟩
  have e₂ := h η d v l hd hv.le hdl hlt Ω P ξ hξ Φ₂ hc.1 ⟨1, hc.2⟩
  obtain ⟨-, hi₁, hi₂, -⟩ := MeasurementExpansion.variance_integrals hξ hl₁ hlt ⟨hd, hd₁⟩ hv hμ
  have he₁ (g : Height) (hg : IsPeriodic l g) (t : ℝ) (ht : 0 < t) :
      condVariance η d v P ξ t Φ₁ g = energy Φ₁ t g := (e₁ g hg t ht).2.2.2
  have he₂ (g : Height) (hg : IsPeriodic l g) (t : ℝ) (ht : 0 < t) :
      condVariance η d v P ξ t Φ₂ g = energy Φ₂ t g := (e₂ g hg t ht).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro Φ hΦ
    rcases hΦ with rfl | rfl
    · exact ⟨e₁, hi₁, hi₁.congr (energy_ae_eq_variance hper he₁)⟩
    · exact ⟨e₂, hi₂, hi₂.congr (energy_ae_eq_variance hper he₂)⟩
  · rw [pointVariance, integral_energy_eq hper he₁]
  · rw [measuredNoise, integral_energy_eq hper he₂]

end KPZ

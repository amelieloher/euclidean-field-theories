module

public import Phi44.Defs.P1b.Noise
public import Phi44.Proofs.P1.DynExist.Gauss4
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Increments of the Brownian motions `B_x(t) = ξ(1_{[0,t]×{x}})`

For `0 ≤ s ≤ t`, `B_x(t) − B_x(s)` is a.s. `ξ(1_{(s,t]×{x}})`, hence `𝒩(0, t−s)`, with fourth moment `c₄ (t−s)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ}

theorem nu_box {s t : ℝ} (hs : 0 ≤ s) (x : Site) :
    latticeNoiseIntensity (Set.Ioc s t ×ˢ {x}) = ENNReal.ofReal (t - s) := by
  unfold latticeNoiseIntensity
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
    Measure.count_singleton, mul_one]
  rw [Set.inter_eq_left.mpr (fun z hz => Set.mem_Ici.mpr (hs.trans hz.1.le)), Real.volume_Ioc]

theorem memLp_timeSiteIndicator (t : ℝ) (x : Site) :
    MemLp (timeSiteIndicator t x) 2 latticeNoiseIntensity := by
  unfold timeSiteIndicator
  refine memLp_indicator_const 2 (by measurability) (1 : ℝ) (Or.inr ?_)
  unfold latticeNoiseIntensity
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, Measure.count_singleton, mul_one]
  exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp)).ne

theorem timeSiteIndicator_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Site) :
    timeSiteIndicator t x = (1 : ℝ) • timeSiteIndicator s x + (Set.Ioc s t ×ˢ {x}).indicator 1 := by
  funext z
  obtain ⟨a, y⟩ := z
  simp only [timeSiteIndicator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Set.indicator, Set.mem_prod,
    Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff, Pi.one_apply]
  by_cases hy : y = x
  · by_cases h1 : a ≤ s
    · by_cases h0 : 0 ≤ a
      · simp [hy, h0, h1, hst.trans' h1, not_lt.mpr h1]
      · have ha := not_le.mp h0
        simp [hy, h0, not_lt.mpr (ha.le.trans hs)]
    · have : ¬ (0 ≤ a ∧ a ≤ s) := fun h => h1 h.2
      by_cases h2 : a ≤ t
      · simp [hy, h1, h2, hs.trans (not_le.mp h1).le, not_le.mp h1]
      · simp [hy, h2, h1]
  · simp [hy]

theorem noise_increment (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Site) :
    HasLaw (fun ω => ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω)
      (gaussianReal 0 (t - s).toNNReal) P := by
  have hk : MemLp ((Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × Site → ℝ)) 2 latticeNoiseIntensity := by
    refine memLp_indicator_const 2 (by measurability) (1 : ℝ) (Or.inr ?_)
    rw [nu_box hs]; exact ENNReal.ofReal_ne_top
  have hlin := hξ.linear 1 _ _ (memLp_timeSiteIndicator s x) hk
  rw [← timeSiteIndicator_sub hs hst] at hlin
  have hvar : ∫ z, ((Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) z) ^ 2 ∂latticeNoiseIntensity = t - s := by
    have : (fun z => ((Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) z) ^ 2) =
        (Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) := by
      funext z; by_cases hz : z ∈ Set.Ioc s t ×ˢ {x} <;> simp [hz]
    rw [this, integral_indicator_one (by measurability)]
    simp [Measure.real, nu_box hs, hst]
  have := hξ.hasLaw _ hk
  rw [hvar] at this
  refine this.congr ?_
  filter_upwards [hlin] with ω hω
  rw [hω]; ring

theorem lintegral_increment_pow_four (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (x : Site) :
    ∫⁻ ω, ENNReal.ofReal ((ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) ^ 4) ∂P =
      ENNReal.ofReal ((t - s) ^ 2) * c4 := by
  have h := noise_increment hξ hs hst x
  rw [h.lintegral_comp (f := fun z => ENNReal.ofReal (z ^ 4)) (by fun_prop), lintegral_pow_four_gaussian,
    Real.coe_toNNReal _ (by linarith)]

end Phi44.Proofs.DynExist

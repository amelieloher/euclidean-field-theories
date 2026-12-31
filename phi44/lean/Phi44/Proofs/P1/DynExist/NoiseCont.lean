module

public import Phi44.Proofs.P1.DynExist.NoiseInc
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Continuity in time of the Brownian motions `ξ(1_{[0,t]×{x}})`

If `t_n → t` then along a subsequence `ξ(1_{[0,t_n]×{x}}) → ξ(1_{[0,t]×{x}})` almost surely (convergence in measure, by the
fourth moment of the increments).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ}

theorem lintegral_noise_pow_four (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : Site) :
    ∫⁻ ω, ENNReal.ofReal ((ξ (timeSiteIndicator s x) ω - ξ (timeSiteIndicator t x) ω) ^ 4) ∂P =
      ENNReal.ofReal ((s - t) ^ 2) * c4 := by
  rcases le_total t s with h | h
  · rw [lintegral_increment_pow_four hξ ht h x]
  · have := lintegral_increment_pow_four hξ hs h x
    rw [show (s - t) ^ 2 = (t - s) ^ 2 by ring, ← this]
    refine lintegral_congr fun ω => ?_
    rw [show (ξ (timeSiteIndicator s x) ω - ξ (timeSiteIndicator t x) ω) ^ 4 =
      (ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) ^ 4 by ring]

theorem exists_subseq_ae_noise (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) [IsFiniteMeasure P] {t : ℝ}
    (ht : 0 ≤ t) (x : Site) {tn : ℕ → ℝ} (htn0 : ∀ n, 0 ≤ tn n) (htn : Tendsto tn atTop (𝓝 t)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      Tendsto (fun i => ξ (timeSiteIndicator (tn (ns i)) x) ω) atTop (𝓝 (ξ (timeSiteIndicator t x) ω)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae (f := fun n ω => ξ (timeSiteIndicator (tn n) x) ω)
    (g := fun ω => ξ (timeSiteIndicator t x) ω) (tendstoInMeasure_of_ne_top fun ε hε hεtop => ?_)
  set e : ℝ := ε.toReal with he
  have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεtop
  have hmeas : ∀ s, 0 ≤ s → AEMeasurable (fun ω => ξ (timeSiteIndicator s x) ω) P := fun s hs =>
    (hξ.hasLaw _ (memLp_timeSiteIndicator s x)).aemeasurable
  have hbound : ∀ n, P {ω | ε ≤ edist (ξ (timeSiteIndicator (tn n) x) ω) (ξ (timeSiteIndicator t x) ω)} ≤
      ENNReal.ofReal ((tn n - t) ^ 2) * (c4 / ENNReal.ofReal (e ^ 4)) := fun n => by
    have hmD : AEMeasurable (fun ω => ENNReal.ofReal ((ξ (timeSiteIndicator (tn n) x) ω -
        ξ (timeSiteIndicator t x) ω) ^ 4)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable (((hmeas _ (htn0 n)).sub (hmeas _ ht)).pow_const 4)
    have hsub : {ω | ε ≤ edist (ξ (timeSiteIndicator (tn n) x) ω) (ξ (timeSiteIndicator t x) ω)} ⊆
        {ω | ENNReal.ofReal (e ^ 4) ≤ ENNReal.ofReal ((ξ (timeSiteIndicator (tn n) x) ω -
          ξ (timeSiteIndicator t x) ω) ^ 4)} := fun ω hω0 => by
      have hω : ε ≤ edist (ξ (timeSiteIndicator (tn n) x) ω) (ξ (timeSiteIndicator t x) ω) := hω0
      show ENNReal.ofReal (e ^ 4) ≤ _
      refine ENNReal.ofReal_le_ofReal ?_
      rw [edist_dist, Real.dist_eq] at hω
      have h1 : e ≤ |ξ (timeSiteIndicator (tn n) x) ω - ξ (timeSiteIndicator t x) ω| := by
        have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hω
        rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at this
      calc e ^ 4 ≤ |ξ (timeSiteIndicator (tn n) x) ω - ξ (timeSiteIndicator t x) ω| ^ 4 :=
            pow_le_pow_left₀ he0.le h1 4
        _ = _ := by rw [pow_abs, abs_of_nonneg (by positivity)]
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hmD (ENNReal.ofReal_pos.mpr (pow_pos he0 4)).ne' ENNReal.ofReal_ne_top).trans ?_)
    rw [lintegral_noise_pow_four hξ (htn0 n) ht x]
    exact (mul_div_assoc _ _ _).le
  have hlim : Tendsto (fun n => ENNReal.ofReal ((tn n - t) ^ 2) * (c4 / ENNReal.ofReal (e ^ 4))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ENNReal.ofReal ((tn n - t) ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun n => (tn n - t) ^ 2) atTop (𝓝 0) := by
        simpa using ((htn.sub_const t).pow 2)
      simpa using ENNReal.tendsto_ofReal this
    have := ENNReal.Tendsto.mul_const h0 (Or.inr (ENNReal.div_ne_top c4_lt_top.ne (ENNReal.ofReal_pos.mpr (pow_pos he0 4)).ne'))
    rwa [zero_mul] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hbound

end Phi44.Proofs.DynExist

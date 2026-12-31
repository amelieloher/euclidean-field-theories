module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Phi44.Proofs.S9.Flow.MovingAverages
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Uniform moment bounds for weak limits

The Gaussian Wick tests of line 2952 converge uniformly on compact sets.
A continuous nonnegative envelope of their squared magnitudes passes
its integral bound to the limit by the Portmanteau inequality.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- A common integral bound for a continuous nonnegative function
passes to the weak limit, including its integrability. -/
public theorem criticalFlow_weakMoment {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) {G : E → ℝ} (hG : Continuous G) (hG₀ : ∀ x, 0 ≤ G x) {B : ℝ}
    (hi : ∀ n, Integrable G (μ n)) (hB : ∀ n, (∫ x, G x ∂(μ n : Measure E)) ≤ B) :
    Integrable G ν ∧ (∫ x, G x ∂(ν : Measure E)) ≤ B := by
  have hB₀ : 0 ≤ B := (integral_nonneg hG₀).trans (hB 0)
  have he (n : ℕ) : (∫⁻ x, ENNReal.ofReal (G x) ∂(μ n : Measure E)) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ hG₀)]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hn : (∫⁻ x, ENNReal.ofReal (G x) ∂(ν : Measure E)) ≤ ENNReal.ofReal B :=
    (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hG hG₀
      (fun _ hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hU)).trans
      (liminf_le_of_le ⟨0, .of_forall fun _ => zero_le⟩ fun z hz => by
        obtain ⟨n, hn⟩ := hz.exists
        exact hn.trans (he n))
  have hνi : Integrable G ν := ⟨hG.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG₀)).2 (hn.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hνi (ae_of_all _ hG₀),
    ENNReal.ofReal_le_ofReal_iff hB₀] at hn
  exact ⟨hνi, hn⟩

/-- Weak limits may be tested with continuous, compact-uniformly
converging functions whose squares have a common integrable envelope. -/
public theorem criticalFlow_envelopedAverages {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) {F : ℕ → E → ℝ} {f G : E → ℝ}
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (ht : ∀ s : Set E, IsCompact s → TendstoUniformlyOn F f atTop s)
    (hG : Continuous G) (hG₀ : ∀ x, 0 ≤ G x) (hFG : ∀ n x, F n x ^ 2 ≤ G x)
    {B : ℝ} (hi : ∀ n, Integrable G (μ n)) (hB : ∀ n, (∫ x, G x ∂(μ n : Measure E)) ≤ B) :
    Tendsto (fun n => ∫ x, F n x ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
  have hfG (x : E) : f x ^ 2 ≤ G x := by
    have hh := (ht {x} isCompact_singleton).tendsto_at (mem_singleton x)
    exact le_of_tendsto (hh.pow 2) (.of_forall fun n => hFG n x)
  have hSq {ρ : ProbabilityMeasure E} {H : E → ℝ} (hi' : Integrable G ρ) (hH : Continuous H)
      (hh : ∀ x, H x ^ 2 ≤ G x) : Integrable (fun x => H x ^ 2) ρ :=
    hi'.mono' (hH.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hh x)
  obtain ⟨hνi, hνB⟩ := criticalFlow_weakMoment hμ hG hG₀ hi hB
  have hh (n : ℕ) := hSq (hi n) (hF n) (hFG n)
  have hh' := hSq hνi hf hfG
  exact criticalFlow_movingAverages hμ hF hf ht hh hh'
    (fun n => (integral_mono (hh n) (hi n) (hFG n)).trans (hB n))
    ((integral_mono hh' hνi hfG).trans hνB)

end Phi44.Proofs

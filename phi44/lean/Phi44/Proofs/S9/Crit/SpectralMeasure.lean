module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular

/-! Weak comparison of finite spectral measures and division by the dispersion,
as used in paper line 2896. -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace Phi44.Proofs

/-- Domination between finite Borel measures can be checked on nonnegative
bounded continuous tests. -/
public theorem critical_measure_le_from_tests {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ F : BoundedContinuousFunction X ℝ≥0, (∫⁻ x, F x ∂μ) ≤ ∫⁻ x, F x ∂ν) : μ ≤ ν := by
  have hc (K : Set X) (hK : IsClosed K) : μ K ≤ ν K := by
    exact le_of_tendsto_of_tendsto'
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK μ)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν)
      (fun n => h (hK.apprSeq n))
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ s)]
  exact iSup_le fun K => iSup_le fun hKs => iSup_le fun hK =>
    (hc K hK).trans (measure_mono hKs)

/-- Once the dispersion-weighted measure is bounded by the reference measure
from both sides, division recovers the spectral density away from zero dispersion.
The zero-dispersion set is assumed null for the limiting spectral measure. -/
public theorem critical_density_of_weighted_bounds {X : Type*} [MeasurableSpace X]
    {μ ρ : Measure X} [IsFiniteMeasure ρ] {ω : X → ℝ≥0∞}
    (hω : Measurable ω) (hzero : ∀ᵐ x ∂μ, ω x ≠ 0) (hfin : ∀ᵐ x ∂μ, ω x ≠ ∞)
    (c : ℝ≥0∞) (hlo : c • ρ ≤ μ.withDensity ω) (hhi : μ.withDensity ω ≤ ρ) :
    ∃ G : X → ℝ≥0∞, Measurable G ∧ μ = ρ.withDensity G ∧
      ∀ᵐ x ∂ρ, c * (ω x)⁻¹ ≤ G x ∧ G x ≤ (ω x)⁻¹ := by
  let ν := μ.withDensity ω
  let : IsFiniteMeasure ν := ⟨(hhi univ).trans_lt (measure_lt_top ρ univ)⟩
  have hac : ν ≪ ρ := Measure.absolutelyContinuous_of_le hhi
  let f := ν.rnDeriv ρ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hν : ρ.withDensity f = ν := Measure.withDensity_rnDeriv_eq _ _ hac
  have hl : ∀ᵐ x ∂ρ, c ≤ f x := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (f := fun _ => c) measurable_const
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hν]
    exact hlo s
  have hh : ∀ᵐ x ∂ρ, f x ≤ 1 := Measure.rnDeriv_le_one_of_le hhi
  refine ⟨fun x => f x * (ω x)⁻¹, hf.mul hω.inv, ?_, ?_⟩
  · change μ = ρ.withDensity (f * ω⁻¹)
    rw [withDensity_mul ρ hf hω.inv, hν]
    exact (withDensity_inv_same hω hzero hfin).symm
  · filter_upwards [hl, hh] with x h₁ h₂
    exact ⟨mul_le_mul_left h₁ _, (mul_le_mul_left h₂ _).trans_eq (one_mul _)⟩

end Phi44.Proofs

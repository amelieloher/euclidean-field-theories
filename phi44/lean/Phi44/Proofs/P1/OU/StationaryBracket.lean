module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bracket integrability under stationarity

In paper line 4997 a time-dependent test is evaluated along the stationary
torus process. An integrable bound in the one-time law gives time-space
integrability and continuity of the expected bracket density.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure E}

/-- A stationary marginal lets a bound in the state variable control
the product-space integral of a varying observable on `[r,t]`. -/
public theorem ou_stationary_observable_integrals
    {r t : ℝ} (X : ℝ → Ω → E) (f : ℝ → E → ℝ)
    (hX : ∀ u ∈ Icc r t, AEMeasurable (X u) P)
    (hstat : ∀ u ∈ Icc r t, P.map (X u) = μ)
    (hf : ∀ u ∈ Icc r t, AEStronglyMeasurable (f u) μ)
    (hjoint : AEStronglyMeasurable (fun (p : ℝ × Ω) => f p.1 (X p.1 p.2))
      ((volume.restrict (Ioc r t)).prod P))
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun u => f u x) (Icc r t))
    {D : E → ℝ} (hD : Integrable D μ) (hDom : ∀ u ∈ Icc r t, ∀ᵐ x ∂μ, ‖f u x‖ ≤ D x) :
    (∀ u ∈ Icc r t, Integrable (fun ω => f u (X u ω)) P) ∧
      Integrable (fun (p : ℝ × Ω) => f p.1 (X p.1 p.2)) ((volume.restrict (Ioc r t)).prod P) ∧
      ContinuousOn (fun u => ∫ ω, f u (X u ω) ∂P) (Icc r t) := by
  have intF (u : ℝ) (hu : u ∈ Icc r t) : Integrable (f u) μ :=
    hD.mono' (hf u hu) (hDom u hu)
  have intX (u : ℝ) (hu : u ∈ Icc r t) : Integrable (fun ω => f u (X u ω)) P := by
    have hh := intF u hu
    rw [← hstat u hu] at hh
    exact hh.comp_aemeasurable (hX u hu)
  have hmap (u : ℝ) (hu : u ∈ Icc r t) (v : E → ℝ) (hv : AEStronglyMeasurable v μ) :
      (∫ ω, v (X u ω) ∂P) = ∫ x, v x ∂μ := by
    rw [← hstat u hu] at hv ⊢
    exact (integral_map (hX u hu) hv).symm
  refine ⟨intX, (integrable_prod_iff hjoint).mpr ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact intX u (Ioc_subset_Icc_self hu)
  · apply (integrable_const (∫ x, D x ∂μ)).mono'
      hjoint.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' := Ioc_subset_Icc_self hu
    change ‖∫ ω, ‖f u (X u ω)‖ ∂P‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hmap u hu' _ (hf u hu').norm]
    exact integral_mono_ae (intF u hu').norm hD (hDom u hu')
  · have hcont' : ContinuousOn (fun u => ∫ x, f u x ∂μ) (Icc r t) := by
      intro u hu
      refine tendsto_integral_filter_of_dominated_convergence D
        (Eventually.mono self_mem_nhdsWithin fun w hw => hf w hw)
        (Eventually.mono self_mem_nhdsWithin fun w hw => hDom w hw) hD ?_
      filter_upwards [hcont] with x hx
      exact hx u hu
    exact hcont'.congr fun u hu => hmap u hu _ (hf u hu)

end Phi44.Proofs

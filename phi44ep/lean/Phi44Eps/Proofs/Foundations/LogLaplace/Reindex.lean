module

public import Phi44Eps.Defs.Core.Cumulant
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Map

/-! # Joint cumulants do not depend on the names of the indices -/

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LogLaplace

/-- The joint cumulant of a family with renamed indices. -/
public theorem jointCumulant_equiv {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : Measure Ω) (e : κ ≃ ι) (F : ι → Ω → ℝ) : jointCumulant μ (fun k => F (e k)) = jointCumulant μ F := by
  have h := CumulantDerivative.partitionSum_map e.toEmbedding (s := univ) fun Q => ∫ ω, ∏ i ∈ Q, F i ω ∂μ
  rw [map_univ_equiv] at h
  simp only [prod_map, Equiv.coe_toEmbedding] at h
  exact h.symm

/-- The joint moments of a family with renamed indices. -/
public theorem hasJointMoments_equiv {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (e : κ ≃ ι) {F : ι → Ω → ℝ}
    (h : HasJointMoments μ fun k => F (e k)) : HasJointMoments μ F := by
  intro Q
  have hQ := h (Q.map e.symm.toEmbedding)
  simpa only [prod_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hQ

end Phi44Eps.Proofs.LogLaplace

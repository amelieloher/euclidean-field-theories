module

public import SigmaModel.Proofs.Lift.GaussianCompare.ClosedJets
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Statements.Lift.Chart

/-! L4036–L4042. Bounds on the open coherent box extend to its closure
when the function is smooth within that closure. -/

public section

namespace SigmaModel.LiftInverseSource

open Filter Set LiftFlatScore LiftGaussianCompareAnalysis
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A jet bound on the interior of a closed convex domain extends to its
ordinary jets on the domain, using within smoothness. -/
theorem jetLe_of_interior {S : Set E} {f : E → F} {r : ℕ} {B : ℝ}
    (hS : IsClosed S) (hc : Convex ℝ S) (hne : (interior S).Nonempty)
    (hf : ContDiffOn ℝ r f S)
    (h : ∀ p ∈ interior S, JetAt r f p B) :
    LiftJetLe r S B f := by
  have hcl := (hc.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
  have hu := uniqueDiffOn_convex hc hne
  refine ⟨hf, fun j hj p hp => ?_⟩
  apply (norm_iteratedFDeriv_le_within hS hc hne hf hp hj).trans
  have hcont := (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hu).norm
  have hmem : p ∈ closure (interior S) := hcl.symm ▸ hp
  have hlim : Tendsto (fun x => ‖iteratedFDerivWithin ℝ j f S x‖)
      (𝓝[interior S] p) (𝓝 ‖iteratedFDerivWithin ℝ j f S p‖) :=
    (hcont p hp).mono interior_subset
  have : NeBot (𝓝[interior S] p) := mem_closure_iff_nhdsWithin_neBot.mp hmem
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he := iteratedFDerivWithin_eq_iteratedFDeriv hu
    ((h x hx).smooth.of_le (by exact_mod_cast hj)) (interior_subset hx)
  rw [he]
  exact (h x hx).norm_le j hj

end SigmaModel.LiftInverseSource

module

public import SigmaModel.Proofs.Point.DifferenceGraph.Graph

/-! # RangeDifferenceGraph (L7429–L7435)

Bounded simultaneous rotation difference quotients determine weak derivatives in
the finite marginal. Rotation-equivariant zonal smoothing gives smooth cylinder
approximations in the ambient exterior gradient graph. The tangent-frame
synthesis retains the squared-norm budget in the Gibbs law.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

open Bg DifferenceGraph

theorem RangeDifferenceGraph.proof : RangeDifferenceGraph.Stmt := by
  classical
  intro n t w hn _ _ β _ μ _ hμ I N hIN J _ z hz κ hκ hb
  let Q := I ∪ N
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_sphUnif hn'
  let : IsProbabilityMeasure (productUnif Q n) := by unfold productUnif; infer_instance
  obtain ⟨h⟩ := marginal_comparable hn' β hμ Q
  choose F hF using fun j => supported_marginal Q (z j) (hz j)
  have hfin (y : N) (τ : RotPlane n) : κ y τ ≠ ∞ :=
    ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp hκ y.val y.property) τ (Finset.mem_univ _)
  have hw (y : N) (τ : RotPlane n) :
      ∀ δ > 0, ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
        ∑ j, ‖weightedQuotient h (extSite I N y) τ θ (F j)‖ ^ 2 ≤ (κ y τ).toReal + δ := by
    apply weighted_bound hn' β hμ Q h F (extSite I N y) τ _ (hfin y τ)
    intro ε hε
    simpa only [← hF, extSite] using hb y.val y.property τ ε hε
  choose D hD hder using fun y : N => fun τ : RotPlane n =>
    finite_weak_derivatives h hn' (extSite I N y) τ F (κ y τ).toReal
      ENNReal.toReal_nonneg (hw y τ)
  let d (j : J) := synthClass N (fun y τ => liftClass Q (D y τ j))
  refine ⟨d, fun j => ?_, ?_⟩
  · rw [hF j]
    exact graph_of_weak_derivatives I N hIN hn' h (F j) (fun y τ => D y τ j)
      (fun o ε hε hε' y τ q => hder y τ o ε hε hε' j q)
  · have henergy : ∑ j, ‖d j‖ ^ 2 ≤ ∑ y : N, ∑ τ, (κ y τ).toReal := by
      calc
        _ ≤ ∑ j, ∑ y : N, ∑ τ, ‖liftClass Q (D y τ j)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => synthClass_bound N _
        _ = ∑ y : N, ∑ τ, ∑ j, ‖D y τ j‖ ^ 2 := by
          simp only [LinearIsometry.norm_map]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_comm]
        _ ≤ _ := Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ _ => hD y τ
    apply (ENNReal.ofReal_le_iff_le_toReal hκ).mpr
    refine henergy.trans_eq ?_
    rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hκ)]
    rw [← Finset.sum_attach N]
    apply Finset.sum_congr rfl
    intro y _
    exact (ENNReal.toReal_sum (fun τ _ => hfin y τ)).symm

end SigmaModel

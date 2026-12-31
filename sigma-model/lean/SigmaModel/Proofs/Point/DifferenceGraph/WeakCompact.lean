module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! Weak compactness of bounded difference quotients, for L7429–L7431. -/

public section

open Filter
open scoped Topology InnerProductSpace

namespace SigmaModel

/-- A bounded net in a real Hilbert space has a weak cluster point inside its
asymptotic norm bound. Continuous linear tests with limits identify that point. -/
theorem weak_cluster_of_eventually_norm_le {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {l : Filter α} [l.NeBot] (f : α → E) (R : ℝ)
    (h : ∀ ε > 0, ∀ᶠ t in l, ‖f t‖ ≤ R + ε) :
    ∃ v : E, ‖v‖ ≤ R ∧
      ∀ (L : E →L[ℝ] ℝ) (r : ℝ), Tendsto (fun t => L (f t)) l (𝓝 r) → L v = r := by
  let F (t : α) := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (f t))
  let B (r : ℝ) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in l, F t ∈ B (R + ε) := by
    filter_upwards [h ε hε] with t ht
    simpa [F, B, Metric.mem_closedBall, dist_zero_right] using ht
  obtain ⟨p, _, hp⟩ := IsCompact.exists_mapClusterPt
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) (R + 1))
    (show map F l ≤ 𝓟 (B (R + 1)) from le_principal_iff.mpr (hb 1 zero_lt_one))
  let v := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual p)
  refine ⟨v, le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have hm : p ∈ B (R + ε) := by
      have hcl := hp.clusterPt.mem_closure_of_mem (B (R + ε))
        (show B (R + ε) ∈ map F l from hb ε hε)
      rw [(WeakDual.isClosed_closedBall (0 : StrongDual ℝ E) (R + ε)).closure_eq] at hcl
      exact hcl
    simpa [v, B, Metric.mem_closedBall, dist_zero_right] using hm
  · intro L r hL
    let a := (InnerProductSpace.toDual ℝ E).symm L
    have he (x : E) : inner ℝ x a = L x := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hc := hp.tendsto_comp (WeakDual.eval_continuous a).continuousAt
    have hfun : (fun p : WeakDual ℝ E => p a) ∘ F = fun t => L (f t) := by
      funext t
      exact he (f t)
    have hr : p a = r := by
      have hh := hc.clusterPt.mono (show map ((fun p : WeakDual ℝ E => p a) ∘ F) l ≤
        𝓝 r by rwa [hfun])
      exact eq_of_nhds_neBot hh
    rw [← he]
    change inner ℝ ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual p)) a = r
    rw [InnerProductSpace.toDual_symm_apply]
    exact hr

end SigmaModel

module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Restriction of finite jets and passage to the closed chart box, L4016. -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Filter Set
open scoped Topology

/-- A jet bound controls each lower-order jet with the same constant. -/
theorem lower_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r k : ℕ} {f : E → F}
    {p : E} {B : ℝ} (h : LiftFlatScore.JetAt r f p B) (hk : k ≤ r) : LiftFlatScore.JetAt k f p B :=
  ⟨h.1.of_le (by exact_mod_cast hk), fun j hj => h.2 j (hj.trans hk)⟩

/-- Smoothness through the indicated order at a boundary point extends the
uniform interior derivative bound to that point. -/
theorem extend_jet_closed_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) (f : E × F → ℝ) (p : E × F)
    (R B : ℝ) (hR : 0 < R) (hp : ‖p.1‖ ≤ R)
    (hf : ContDiffAt ℝ r f p)
    (hj : ∀ q, ‖q.1‖ < R → LiftFlatScore.JetAt r f q B) :
    LiftFlatScore.JetAt r f p B := by
  refine ⟨hf, fun k hk => ?_⟩
  have hmem : p.1 ∈ closure (Metric.ball (0 : E) R) := by
    rw [closure_ball _ hR.ne']
    simpa [Metric.mem_closedBall, dist_zero_right] using hp
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have ht : Tendsto (fun j => (v j, p.2)) atTop (𝓝 p) := hlim.prodMk_nhds tendsto_const_nhds
  have hcont := (hf.continuousAt_iteratedFDeriv (k := k) (by exact_mod_cast hk)).norm
  exact le_of_tendsto' (hcont.tendsto.comp ht) fun j =>
    (hj (v j,p.2) (by simpa [Metric.mem_ball, dist_zero_right] using hv j)).norm_le k hk

end SigmaModel.LiftUncutSmoothProof

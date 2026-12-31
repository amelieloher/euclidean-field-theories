module

public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow

/-! The covariance part of the flow exports on the last stop of each tuned torus (paper line 3072). -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped Topology ENNReal

/-- Specialize the wave estimate (S4) to the tuned stop and retain the second moments
needed for the finite-torus comparison. -/
public theorem covariance_tuned_exports (h : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ m ≤ M,
        SubGaussianMoments D.b D.Q M C (T.lam M) g M ∧
        ∀ j : TorusSite (D.levSide M m),
          MemLp (wave j) 2 (T.law M m) ∧
          0 < sqNorm (T.law M m) (wave j) ∧
          ‖(((sqNorm (T.law M m) (wave j)).toReal)⁻¹ : ℂ) -
              (convSymbol (refCov D.b m (D.levSide M m) (T.nu M m)
                (schedAt D.b M D.θ m)) j)⁻¹‖ ≤ C * T.coup M m ^ 2 := by
  obtain ⟨K₀, _, hr⟩ := h
  obtain ⟨r, hr⟩ := hr.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hr, eventually_ge_atTop (3 : ℕ)] with b hb h3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hsmall⟩ := hK'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall] with g hg
  intro T M hM m hm
  let s := Stop.last b θ M hM h3 hodd hratio.1
  obtain ⟨r', hcoords⟩ := T.isFlowCoords M hM
  have hexp := hg M s (T.lam M) (T.isTunedMass M hM) _ r' _ hcoords m hm
  exact ⟨hexp.2.2.1, fun j =>
    ⟨(hexp.2.2.2.1 j).1, (hexp.2.2.2.1 j).2.1, (hexp.2.2.2.1 j).2.2.2.1⟩⟩

end Phi44.Proofs

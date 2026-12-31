module

public import Phi44.Proofs.P1.Chi.StopRecursion
public import Phi44.Statements.S8b.Exports

/-!
# Wave bounds at the terminal level of a stop

Specialize the moment and inverse-covariance estimates in Proposition 8.22
to the terminal level (paper line 2989).
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Phi44.Proofs

/-- At each stop the terminal wave satisfies the precision estimate with
the terminal mass, and all preceding levels have sub-Gaussian moments. -/
public theorem chi_stop_exports_of (h : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ E > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ {c C : ℝ} (M : ℕ) (s : Stop D.b D.θ M) (T : ChiStopCoordinates D g c C s),
        SubGaussianMoments D.b D.Q M E T.mass g s.n ∧
        ∀ j : TorusSite (D.levSide M s.n),
          let μ := levelLaw D.b D.Q M T.mass g s.n
          let ν := T.stiffness s.n T.mass
          let gm := T.coupling s.n T.mass
          MemLp (wave j) 2 μ ∧ 0 < sqNorm μ (wave j) ∧
          ‖((((sqNorm μ (wave j)).toReal)⁻¹ : ℝ) : ℂ) -
            (convSymbol (refCov D.b s.n (D.levSide M s.n) ν s.θ') j)⁻¹‖ ≤ E * gm ^ 2 := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, hϱ⟩ := h.exists
  unfold TunedSetup.Eventually
  filter_upwards with κ
  filter_upwards [hϱ] with b hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hC
  filter_upwards [hC] with W hW
  obtain ⟨E, hE, hW⟩ := hW
  refine ⟨E, hE, ?_⟩
  filter_upwards [hW] with g hG
  intro c C M s T
  have hmass : T.mass ∈ T.domain := mem_of_mem_nhds T.near_mass
  have hcoords : IsFlowCoords b Q M θ g s.sched s.n {T.mass} T.stiffness T.remainder T.coupling := by
    intro m hm l hl
    have hl' : l = T.mass := Set.mem_singleton_iff.mp hl
    subst l
    exact T.coords m hm _ hmass
  have hh := hG M s T.mass T.isStop T.stiffness T.remainder T.coupling hcoords s.n le_rfl
  refine ⟨hh.2.2.1, fun j => ?_⟩
  obtain ⟨hLp, hpos, _, herr, _⟩ := hh.2.2.2.1 j
  exact ⟨hLp, hpos, by simpa only [s.sched_n, Complex.ofReal_inv, TunedSetup.levSide] using herr⟩

end Phi44.Proofs

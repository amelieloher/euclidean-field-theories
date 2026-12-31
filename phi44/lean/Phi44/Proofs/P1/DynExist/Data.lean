module

public import Phi44.Statements.P1.SusceptibilityAsymptotics
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.TunedTori
public import Phi44.Proofs.P1.DynExist.Setup

/-!
# The data of the tuned tori for small `g`

For `g` small: the critical law is well defined, and there are tuned masses `λ_M` of the tori of side `Q b^M`, `b ≥ 3`, with
`λ_M → λ_c` and Gibbs measures converging locally with all moments to the critical law.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44.Proofs.DynExist

theorem criticalLawWellDefined_of (h1 : CriticalPoint.Stmt) (h6 : FreeStateLaw.Stmt)
    (h7 : FreeStateCorrelationsNonnegative.ofLimit.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g, 0 < g → g ≤ g₀ → CriticalLawWellDefined g := by
  obtain ⟨g₀, hg₀, _, _, _, _, h⟩ := h1
  refine ⟨g₀, hg₀, fun g hg hgg => ?_⟩
  have hh := h g hg hgg
  exact ⟨hh.1, fun lam => (h6 g hg lam).2.1, fun lam => (h6 g hg lam).2.2,
    fun lam x => h7 g hg lam (freeState g lam) (h6 g hg lam).1 (h6 g hg lam).2.2 x,
    hh.2.2.2.2.2.2.1⟩

theorem exists_tuned_data (h2 : TunedTori.Stmt) (h4 : TunedFlowExists.Stmt) :
    ∃ (D : TunedSetup) (u : ℝ), 3 ≤ D.b ∧ 0 < u ∧ ∀ g ∈ Set.Ioo 0 u, ∃ lam : ℕ → ℝ,
      Tendsto lam atTop (𝓝 (criticalMass g)) ∧
      ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (lam M) g)) (criticalLaw g) := by
  obtain ⟨D, hb, hD⟩ := exists_setup (setup_eventually_and h2 h4)
  have hev := hD.1.and hD.2
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  refine ⟨D, u, hb, hu, fun g hg => ?_⟩
  obtain ⟨hlam, ⟨T⟩⟩ := hsub hg
  exact ⟨T.lam, (hlam T.lam T.isTunedMass).1, (hlam T.lam T.isTunedMass).2⟩

end Phi44.Proofs.DynExist

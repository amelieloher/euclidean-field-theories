module

public import YMFlow.M2.Proofs.GaussEquation.PartHS

/-!
# x.gaussequation (09:110-146)

The Gaussian law of the step (`PartPSD`, from l.fluctuation (vi)), (e.interpolation) with `𝖷^f = Γ∂φ_f`
(`PartInterp`), (e.covformula) (`PartCov`) and the Helffer-Sjöstrand equation of the Gaussian law (`PartHS`).
Only `Fluctuation.Stmt` is used.
-/

public section

namespace YMFlow.M2.Proofs.GaussEquation

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.PolyBridge.Stmt N) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    (_root_.YMFlow.Interpolation.Stmt N ε K) → _root_.YMFlow.M2.GaussEquation.Stmt N ε K :=
  fun _ _ _ _ hFl _ => ⟨partPSD hFl, partInterp hFl, partCov hFl, partHS hFl⟩

end YMFlow.M2.Proofs.GaussEquation

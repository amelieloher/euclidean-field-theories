module

public import YMFlow.M3.Statements.Frames
public import YMFlow.M3.Proofs.Scaling.FundSol
public import YMFlow.M3.Proofs.Scaling.ClassN

/-!
# x.scaling (B:418, B:616, B:632)

(i) `isFundSol_fluxScale` (helper `FundSol`): the families at the flux `b⁻²t` are families of l.kernels for `X/b²`;
(ii) `isClassO_G` (helper `ClassG`): `𝒢_f = 𝔰G̊_R𝔰* + O₀`; `isClassO_N` (helper `ClassN`): `𝒩_f = b⁻³N̊_R + O₋₁`;
(iii) `Gcirc_scale`, `Scirc_scale`, `Ncirc_scale` (helper `Cont`): the continuum kernels scale (`b⁻²`, `b⁻²`, `b⁻³`).
-/

public section

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), _root_.YMFlow.M3.Scaling.Stmt N ε K := by
  intro N ε K q _ Fd X _ b hb
  refine ⟨fun G S hGS => ⟨isFundSol_fluxScale _ hb hGS, isClassO_G hGS hb, ?_⟩,
    fun t R x _ _ => ⟨fun i j => Gcirc_scale hb X t R i j x, Scirc_scale hb X t R x,
      fun i => Ncirc_scale hb X t R i x⟩⟩
  have h := isClassO_N hGS hb
  rw [← FfN_eq] at h
  exact h

end YMFlow.M3.Proofs.Scaling

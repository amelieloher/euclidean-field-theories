module

public import YMFlow.M456.Statements.Restrict
public import YMFlow.M2.Statements.Linear
import YMFlow.M456.Proofs.CubeProblem.Resid

/-!
# Proof of x.cubeproblem (13:115-143)

`μ = μ_m`, `F = ρ(U(p))`, `𝔡_R` the fields of `𝔡(μ_m)` on the internal links of `[-R,R]⁴`.
* `∂F ∈ 𝔡_R` (13:123): Bochner's formula (x.hsform) at the smooth energy `H_m` (`Smooth`, `Solve`), and
  `∂F` lives on the four links of `p` (`Support`).
* `𝖷_F = H⁻¹∂F` exists (Lemma l.hs, smooth clause) and `‖𝖷‖²_𝓗 = var_m F > 0` for every solution, so
  `cgm_{*,m} = ‖𝖷‖_𝓗^{-2}` (`Variance`, `Solve`).
* `𝔡_R` is a closed subspace of the energy space, and the projection `𝖷_{F,R}` exists by Lax–Milgram
  (`Proj`); `cgm^D_{m,R} = ‖𝖷_{F,R}‖_𝓗^{-2}` (`Dir`).
* `cgm_* ≤ cgm^D` (`Order`), (e.dualdifference) (`Variance`), (e.projection) via x.hssquare (`Resid`).
-/

public section

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.HSForm.Stmt N) → (_root_.YMFlow.M2.HSBound.Stmt N) →
    (_root_.YMFlow.M2.HSSquare.Stmt N) → (_root_.YMFlow.M2.Composed.Stmt N ε K) →
    _root_.YMFlow.M456.CubeProblem.Stmt N ε K := by
  intro N ε K hForm hB hSq hC F m hm R hR hRL
  have hL : 2 ≤ ((F.side m : ℕ+) : ℕ) := by omega
  have hR1 : 1 ≤ R := by omega
  have hlaw := isLaw_law hC F m hm
  obtain ⟨Xf, hXf, hwf, -⟩ := exists_XF hB hC F m hm
  obtain ⟨Y, hY⟩ := exists_isHSProjOn hlaw (internalLinks (centredCubeT R)) hwf.1
  exact ⟨inFdOn_grad hForm F m hm hR1 hL, ⟨Xf, hXf⟩, ⟨Y, Xf, hXf, hY⟩,
    solution_norm hB hC F m hm hL, dir_norm hForm hB hC F m hm hR1 hL, cgmStar_le_cgmDir F m hm R,
    dualdifference hB hC F m hm R hL,
    fun X Y hX hP => projection_eq hForm hB hSq hC F m hm hR1 hL X Y hX hP⟩

end YMFlow.M456.Proofs.CubeProblem

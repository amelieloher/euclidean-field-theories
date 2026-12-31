module

public import KPZ.Statements.Foundations.Tools
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Tools.MaxPrinciple
import KPZ.Proofs.Foundations.Flow.Tools.IsoKernel

/-!
# Heights, maximum principle, isometries of the torus

This file proves `HeightBasics`, `MaximumPrinciple` and `TorusIsometry`; the proofs are in `Tools/`.
The kernel transport follows `Weight/Profile` (`pullback_shift`, `noisePullback_eq_of_ae`) and
`Split/Transform`; the rest uses Mathlib (`IsProjectiveLimit.unique`, `Measurable.iSup`,
`laplacian_eq_iteratedFDeriv_orthonormalBasis`, `stdGaussian_map`, `infinitePi_map_pi`).
-/

public section

namespace KPZ.Foundations

theorem heightBasics : HeightBasics.Stmt := by
  intro l hl hlt
  refine ⟨Tools.continuous_cellMean hl hlt, Tools.continuous_center hl hlt, Tools.measurable_osc,
    Tools.measurableSet_isPeriodic l, fun h hp => ⟨Tools.bounded_of_periodic hl hlt hp,
    Tools.abs_center_le_osc hl hlt hp⟩, fun μ ν _ _ hmap => Tools.eq_of_map_eval hmap⟩

theorem maximumPrinciple : MaximumPrinciple.Stmt := by
  intro l hl hlt a b _ δ B hc hp h2 hd M hM t ht x
  exact Tools.abs_le_of_abs_initial hl hlt hc hp h2 hd hM ht x

theorem torusIsometry : TorusIsometry.Stmt := by
  intro η d v l hd hv hdl hlt e he S
  have hl : 0 < l := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  exact ⟨Tools.measurable_isoMap e, Tools.map_isoMap e hl hlt he,
    fun Ω _ ξ hξ I hI hb _ _ _ x y ω =>
      Tools.transitionKernel_isoMap η hd hv hl hlt hI hb e he ξ hξ _ _ x y ω⟩

end KPZ.Foundations

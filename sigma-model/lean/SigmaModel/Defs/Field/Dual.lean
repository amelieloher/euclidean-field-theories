module

public import SigmaModel.Defs.Gradient

/-! # e.point.dual (L7502–L7508)

Use the fixed Gibbs conditional law on finite sets of sites, also on the plane.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The test energy in (e.point.dual). The scale is `T(s) = s² / β`.
Components are indexed by any finite tensor index type. -/
noncomputable def pointTestEnergy {n : ℕ} {ι I : Type*} [Fintype ι] [Fintype I]
    (ν : Measure (Config ι n)) (β s : ℝ) (f : I → LocalFun ι n) : ℝ :=
  (∫ q, ∑ i, ‖(f i).val q‖ ^ 2 ∂ν) +
    s ^ 2 / β * (∫ q, ∑ i, ∑ x : ι, ‖(f i).grad q x‖ ^ 2 ∂ν)

/-- The absolute pairing in (e.point.dual), contracting the tensor indices. -/
noncomputable def pointTestPairing {n : ℕ} {ι I : Type*} [Fintype I]
    (ν : Measure (Config ι n)) (v : Config ι n → EuclideanSpace ℂ I)
    (f : I → LocalFun ι n) : ℝ≥0∞ :=
  ENNReal.ofReal ‖∫ q, ∑ i, star (v q i) * (f i).val q ∂ν‖

/-- The conditional dual norm (e.point.dual). Use zero on fibres outside L².
`PointDual.Stmt` gives measurability and `PointGlobal.Stmt` supplies a.e. L² fibres. -/
noncomputable def pointDual {n t w : ℕ} {I : Type*} [Fintype I]
    (β s : ℝ) (Q : Finset (Site t w))
    (V : Config (Site t w) n → EuclideanSpace ℂ I) (η : Config (Site t w) n) :
    ℝ≥0∞ := by
  classical
  let ν := condLaw β Q η
  let v := fun q => V (glue Q q η)
  exact if MemLp v 2 ν then
    ⨆ (f : I → LocalFun Q n) (_ : pointTestEnergy ν β s f ≤ 1), pointTestPairing ν v f
    else 0

end SigmaModel

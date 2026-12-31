module

public import SigmaModel.Statements.Reflection.Periods

/-! `PeriodMatrixIndex`: cardinality of the period quotient used at L6644. -/

public section

namespace SigmaModel

theorem PeriodMatrixIndex.proof : PeriodMatrixIndex.Stmt := by
  intro D hD
  have hinj : Function.Injective (Matrix.toLin' D) := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_toLin'_eq_bot_iff]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hD hv
  let bN : Module.Basis (Fin 2) ℤ (LinearMap.range (Matrix.toLin' D)) :=
    (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.ofInjective _ hinj)
  have h := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 2)) (Bg.periodLattice D) bN
  have hdet : (Pi.basisFun ℤ (Fin 2)).det (fun i => (bN i : Fin 2 → ℤ)) = D.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp [bN, Module.Basis.toMatrix_apply]
  have hcard : Nat.card (Bg.Lattice ⧸ Bg.periodLattice D) = D.det.natAbs :=
    h.trans (congrArg Int.natAbs hdet)
  refine ⟨?_, hcard⟩
  exact Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.2 hD)

end SigmaModel

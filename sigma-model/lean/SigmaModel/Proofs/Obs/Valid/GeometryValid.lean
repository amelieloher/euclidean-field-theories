module

public import SigmaModel.Statements.Obs.Density
public import SigmaModel.Proofs.Obs.Fold.FreeKernelFold
public import SigmaModel.Proofs.Obs.Valid.RootPositivity

/-! GeometryValid, L932–L946, L1011, L1032 and L1096. -/

public section

namespace SigmaModel

open ObsValid ExpSquareSymmetry
open scoped Matrix

theorem GeometryValid.proof : GeometryValid.Stmt := by
  intro φ A F c₀ c B d R hd hdc hc hR L _ κ C ε hg hκ hκ0 hT hε hε0
  have hRpos : 0 < R := by
    have h : 0 < c * R := lt_of_lt_of_le (by positivity) hR
    exact pos_of_mul_pos_right h hc.le
  have hc₀ : 0 ≤ c₀ := by linarith
  refine ⟨⟨hd, hdc, hRpos⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y μ ν
    change ε i (toLattice (-y)) ν μ = ε i (toLattice y) μ ν
    rw [toLattice_neg']
    exact (hε i).1.symm _ _ _
  · intro i μ S
    exact plane_row_bound (hε i).1 hRpos hR μ S
  · intro i w _ _ f
    have hfold := FreeKernelFold.proof φ A F L κ C hg hκ hκ0 hT i w
    have he : freeKernel φ L w i =
        foldKernel (Periods.square w w).lift (Periods.square w w).proj (convKer (κ i)) :=
      funext fun x => funext fun y => hfold x y
    rw [he]
    exact torus_root_gram (d := d) (R := R) (hε i).1 hc.le hc₀ f
  · intro i w _ _ f
    exact torus_root_nonneg (d := d) (R := R) (hε i).1 hc.le f
  · intro i g e f
    exact plane_square (hε i).1.turn (hε i).2 g e f
  · intro y μ ν
    change ε 0 (toLattice y) μ ν = if y = 0 ∧ μ = ν then √(1 - c₀) else 0
    rw [hε0]
    have hz : toLattice y = 0 ↔ y = 0 := by
      have hzero : toLattice (0 : Site 0 0) = 0 := by
        ext j
        fin_cases j <;> simp [toLattice, coordInt]
      rw [← hzero]
      exact planeEquiv.injective.eq_iff
    simp [edgeScalar, hz]

end SigmaModel

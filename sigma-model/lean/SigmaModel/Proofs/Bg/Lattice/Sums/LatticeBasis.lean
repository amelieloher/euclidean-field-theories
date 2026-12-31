module

public import SigmaModel.Statements.Bg.Lattice.Lattice
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Lattice basis changes

`LatticeBasis` justifies the unimodular column shear at L7110.
-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

open scoped Matrix

private lemma matrix_factor_of_period_le {D E : Matrix (Fin 2) (Fin 2) ℤ}
    (h : periodLattice E ≤ periodLattice D) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, E = D * U := by
  have hcol (j : Fin 2) : ∃ z : Lattice, D *ᵥ z = E.col j := by
    have hj : E.col j ∈ periodLattice E :=
      ⟨Pi.single j 1, Matrix.mulVec_single_one E j⟩
    exact h hj
  choose z hz using hcol
  let U : Matrix (Fin 2) (Fin 2) ℤ := fun i j => z j i
  refine ⟨U, ?_⟩
  ext i j
  exact (congrFun (hz j) i).symm

theorem LatticeBasis.proof : LatticeBasis.Stmt := by
  intro D E hD _hE
  constructor
  · intro h
    obtain ⟨U, hU⟩ := matrix_factor_of_period_le h.ge
    obtain ⟨V, hV⟩ := matrix_factor_of_period_le h.le
    have hinj : Function.Injective (fun M : Matrix (Fin 2) (Fin 2) ℤ => D * M) :=
      Matrix.mul_right_injective_iff_mulVec_injective.mpr
        (Matrix.mulVec_injective_of_det_ne_zero hD)
    have hUV : U * V = 1 := hinj (by
      change D * (U * V) = D * 1
      rw [← Matrix.mul_assoc, ← hU, ← hV, Matrix.mul_one])
    exact ⟨U, Matrix.isUnit_det_of_right_inverse hUV, hU⟩
  · rintro ⟨U, hU, hE⟩
    subst E
    apply le_antisymm
    · rintro x ⟨z, hz⟩
      refine ⟨U⁻¹ *ᵥ z, ?_⟩
      change (D * U) *ᵥ (U⁻¹ *ᵥ z) = x
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]
      exact hz
    · rintro x ⟨z, hz⟩
      exact ⟨U *ᵥ z, (Matrix.mulVec_mulVec z D U).trans hz⟩

end SigmaModel.Bg

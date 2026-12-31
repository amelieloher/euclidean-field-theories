module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Defs.S7.Capacity
import Phi44.Proofs.S7.Capacity.Matrix
import Mathlib.Tactic.Linarith

/-!
# Bilinear form of the renewed curvature

The identity in paper line 1183 follows by polarizing the Schur minimum.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_symm_mul_self_transpose {X Y : Type*} [Fintype X] [Fintype Y]
    (T : Matrix X Y ℝ) (M : Matrix Y Y ℝ) (hM : M.IsSymm) :
    (T * M * Tᵀ).IsSymm := by
  change (T * M * Tᵀ)ᵀ = T * M * Tᵀ
  simp only [transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

private theorem capacity_bilinear_polarize {X : Type*} [Fintype X]
    (A : Matrix X X ℝ) (hA : A.IsSymm) (f g : X → ℝ) :
    (f + g) ⬝ᵥ (A *ᵥ (f + g)) = f ⬝ᵥ (A *ᵥ f) + g ⬝ᵥ (A *ᵥ g) +
      2 * (f ⬝ᵥ (A *ᵥ g)) := by
  have he : g ⬝ᵥ (A *ᵥ f) = f ⬝ᵥ (A *ᵥ g) := hA.dotProduct_mulVec_comm
  simp only [mulVec_add, add_dotProduct, dotProduct_add, he]
  ring

/-- Bilinear identity for `renewedCurvature`, specialized to matrix entries
by taking the two fields to be coordinate vectors. -/
public theorem capacity_schur_bilinear_of (hSq : CompletingSquare.Stmt)
    {b N' : ℕ} [NeZero b] [NeZero N']
    {S D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ}
    (hA : (S + (blockAvg b N')ᵀ * blockAvg b N').PosDef)
    (hAD : (S + (blockAvg b N')ᵀ * blockAvg b N' + D).PosDef) (hD : D.IsSymm)
    (h g : TorusField N') :
    let A := S + (blockAvg b N')ᵀ * blockAvg b N'
    let v := fun f => columnMatrix b S D *ᵥ f
    let j := fun f => A⁻¹ *ᵥ ((blockAvg b N')ᵀ *ᵥ f)
    let e := fun f => v f - j f
    h ⬝ᵥ (renewedCurvature b S D *ᵥ g) = v h ⬝ᵥ (D *ᵥ v g) + e h ⬝ᵥ (A *ᵥ e g) := by
  intro A v j e
  have hAs : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hT : (renewedCurvature b S D).IsSymm := capacity_symm_mul_self_transpose _ _
    ((isHermitian_iff_isSymm.mp hA.inv.isHermitian).sub (isHermitian_iff_isSymm.mp hAD.inv.isHermitian))
  have hv : v (h + g) = v h + v g := by simp only [v, mulVec_add]
  have he : e (h + g) = e h + e g := by
    change v (h + g) - j (h + g) = (v h - j h) + (v g - j g)
    rw [hv]
    simp only [j, mulVec_add]
    abel
  have eq (f : TorusField N') :
      f ⬝ᵥ (renewedCurvature b S D *ᵥ f) = v f ⬝ᵥ (D *ᵥ v f) + e f ⬝ᵥ (A *ᵥ e f) :=
    (capacity_schur_minimum_of hSq hA hAD f).2
  have eqSum := eq (h + g)
  rw [hv, he, capacity_bilinear_polarize _ hT, capacity_bilinear_polarize _ hD,
    capacity_bilinear_polarize _ hAs] at eqSum
  linarith only [eqSum, eq h, eq g]

end Phi44.Proofs

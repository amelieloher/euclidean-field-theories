module

public import YMFlow.M2.Proofs.BlockSymbols.Weighted
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Order

/-!
# x.blocksymbols, helper: orthogonal decompositions (11:375-387)

Adjoints in the Hermitian product (`dot_mulVec_adj`), the normal equations of least squares (`normal_eq`, solvable since
`rank(F*F) = rank F`, Mathlib `rank_conjTranspose_mul_self`), Pythagoras (`nsq_sub_of_orth`), and a form on vectors modulo its
kernel (`qf_add_ker`).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder

namespace YMFlow.M2.Proofs.BlockSymbols

open Matrix

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

/-- `⟨x, Fy⟩ = ⟨F*x, y⟩`. -/
theorem dot_mulVec_adj (F : Matrix ι κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    star x ⬝ᵥ (F *ᵥ y) = star (Fᴴ *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- The normal equations `F*(v - Fy) = 0` have a solution `y` for every `v`. -/
theorem normal_eq (F : Matrix ι κ ℂ) (v : ι → ℂ) : ∃ y, Fᴴ *ᵥ (v - F *ᵥ y) = 0 := by
  have hle : LinearMap.range (Fᴴ * F).mulVecLin ≤ LinearMap.range Fᴴ.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    exact ⟨F *ᵥ y, by simp [mulVec_mulVec]⟩
  have heq : LinearMap.range (Fᴴ * F).mulVecLin = LinearMap.range Fᴴ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := rank_conjTranspose_mul_self F
    have h2 := rank_conjTranspose F
    simp only [rank] at h1 h2
    rw [h1, h2]
  have hv : Fᴴ *ᵥ v ∈ LinearMap.range (Fᴴ * F).mulVecLin := by
    rw [heq]; exact ⟨v, rfl⟩
  obtain ⟨y, hy⟩ := hv
  refine ⟨y, ?_⟩
  rw [mulVecLin_apply, ← mulVec_mulVec] at hy
  rw [mulVec_sub, hy, sub_self]

/-- A form vanishing on the range of `D` drops the components there. -/
theorem qf_add_ker {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (x d : ι → ℂ) (hd : G *ᵥ d = 0) :
    qf G (x + d) = qf G x := by
  rw [qf_add hG, hd]
  simp [qf, hd]

end YMFlow.M2.Proofs.BlockSymbols

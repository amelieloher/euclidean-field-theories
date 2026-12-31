module

public import Phi44.Defs.S7.Energy
public import Phi44.Proofs.S8a.StepA.BlockActions
import Phi44.Proofs.S8a.StepA.Symmetry

/-!
# Lattice symmetry at the output level

Apply the change of variables to the translation, permutation and
reflection actions of Definition 8.1.
-/

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Pullback by a permutation of the coordinate axes. -/
@[expose] public def stepA_axisEquiv (σ : Equiv.Perm (Fin 4)) : TorusSite N ≃ TorusSite N where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Site reflection as an equivalence. -/
@[expose] public def stepA_reflectEquiv (k : Fin 4) : TorusSite N ≃ TorusSite N :=
  ⟨stepA_reflect k, stepA_reflect k, stepA_reflect_involutive k, stepA_reflect_involutive k⟩

/-- The block pushforward preserves the lattice symmetries of the energy. -/
public theorem stepA_rgStep_lattice {H : TorusField (b * N) → ℝ} (hH : IsLatticeSymmetric H) :
    IsLatticeSymmetric (rgStep b N H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a φ
    exact stepA_rgStep_equiv (Equiv.addRight a) (Equiv.addRight (scaleSite b a))
      (stepA_block_translate a) (hH.1 _) φ
  · intro σ φ
    exact stepA_rgStep_equiv (stepA_axisEquiv σ) (stepA_axisEquiv σ)
      (stepA_block_permute σ) (hH.2.1 σ) φ
  · intro k φ
    exact stepA_rgStep_equiv (stepA_reflectEquiv k) (stepA_reflectEquiv k)
      (stepA_block_reflect k) (hH.2.2 k) φ

end Phi44.Proofs

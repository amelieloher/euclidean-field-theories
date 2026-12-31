module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SigmaModel.Defs.Density

/-!
# u.model.free-inverse

The counting-coordinate recursion (L778–L795) and constant reproduction.
Used by p.obs.scalar and the free input to l.obs.isometry and the density prefix
(L899–L946, L1032–L1036). The only input is the bump and legal block size at L763.
The scalar recursion admits sides one and two.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The normalized bump average preserves constant vectors on every nonempty period. -/
def FreeAverage.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ (L : ℕ) [NeZero L], 8 ≤ L →
    (∀ k : Fin L × Fin L, 0 ≤ obsWeight φ L k) ∧
    (∑ k, obsWeight φ L k) = 1 ∧
    ∀ (w : ℕ) [NeZero w], obsMatrix φ L w *ᵥ (fun _ => 1) = fun _ => 1

/-- The kernel is symmetric positive semidefinite, with precisely the constants in its kernel.
The fine matrix in the next Schur complement is positive definite and has unit determinant. -/
def FreeInverse.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ (L : ℕ) [NeZero L], 8 ≤ L →
    ∀ (w : ℕ) [NeZero w], 1 ≤ w → ∀ i : ℕ,
      let K := freeKernel φ L w i
      let Q := obsMatrix φ L w
      let M := freeKernel φ L (L * w) i + Qᵀ * Q
      K.PosSemidef ∧
      (∀ f : Site w w → ℝ, K *ᵥ f = 0 ↔ ∃ c : ℝ, ∀ x, f x = c) ∧
      M.PosDef ∧ IsUnit M.det ∧
      freeKernel φ L w (i + 1) = freeStep φ L w (freeKernel φ L (L * w) i)

end SigmaModel

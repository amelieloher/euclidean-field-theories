module

public import SigmaModel.Statements.Bg.Kernels.BlockFourier
public import SigmaModel.Statements.Bg.Kernels.Periodization

/-!
# b.kernel-algebra, from the fine to the coarse torus

Every step of the recursion reads a kernel of the grid `G_i` as a cell kernel on digits times
`G_{i+1}`, for square and for inclined blocks and any lattice of periods.

-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- Folding a fine convolution kernel over the periods `W Γ'` is folding its cell kernel
over `Γ'`. -/
def KernelRefold.Stmt : Prop :=
  ∀ (W : Matrix (Fin 2) (Fin 2) ℤ) (D : Finset Lattice), W.det ≠ 0 → IsDigitSet W D →
    ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (q : Lattice →+ G) (q' : Lattice →+ G'),
      Function.Surjective q → Function.Surjective q' →
      (∀ z, q z = 0 ↔ ∃ Y, q' Y = 0 ∧ z = W *ᵥ Y) →
      ∃ e : D × G' ≃ G, (∀ (x : D) (Y : Lattice), e (x, q' Y) = q (W *ᵥ Y + x.val)) ∧
        ∀ (R : Type) [NormedAddCommGroup R] (K : Lattice → R) (x y : D × G'),
          (∑' z : {z : Lattice // q z = e y - e x}, K z) =
            periodizeKernel q' (fun (i j : D) Z => K (W *ᵥ Z + j.val - i.val)) x y

end SigmaModel.Bg

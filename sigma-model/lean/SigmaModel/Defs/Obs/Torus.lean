module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import SigmaModel.Defs.Obs.Grid
public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# Tori with any lattice of periods, and folded kernels (paper, L782, L1047-L1055, L6644, L6652)

A torus is a quotient `G` of the plane with a chosen lift of each site. The plane itself is the case
of no periods. Nothing else about the shape of the periods is asked for; where the paper needs long
periods, `Periods.Long` says so. Kernels live on the plane. `foldKernel` sums them over the lifts of
the second argument, which is "we sum translates to periodise" of L782. The same definition serves
sites, edges and rows of the energy.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- A torus `ℤ²/Γ` (or the plane) with a lift of each of its sites. -/
structure Periods (G : Type) [AddCommGroup G] where
  /-- the projection of the plane -/
  proj : Lattice →+ G
  /-- a lift of each site -/
  lift : G → Lattice
  /-- it is a lift -/
  proj_lift : ∀ x, proj (lift x) = x

/-- The plane. -/
def Periods.plane : Periods Lattice where
  proj := AddMonoidHom.id Lattice
  lift := id
  proj_lift _ := rfl

/-- The torus with periods `t, w` of `Defs/Spins.lean`, with centred lifts. -/
def Periods.square (t w : ℕ) : Periods (Site t w) where
  proj :=
    { toFun := fun x => ((x 0 : ZMod t), (x 1 : ZMod w))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  lift x := ![x.1.valMinAbs, x.2.valMinAbs]
  proj_lift x := by simp

namespace Periods

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Every period except zero has length at least `ℓ`. -/
def Long (T : Periods G) (ℓ : ℝ) : Prop := ∀ z, z ≠ 0 → T.proj z = 0 → ℓ ≤ euclNorm z

/-- The unit steps of the torus. -/
def step (T : Periods G) (μ : Fin 2) : G := T.proj (unitStep μ)

/-- The distance on the torus: the least length of a lift of the displacement. -/
noncomputable def dist (T : Periods G) (x y : G) : ℝ := ⨅ z : {z : Lattice // T.proj z = y - x},
    euclNorm z

/-- `T'` is the torus of the blocks of `T`: the periods of `T` are `𝖶 Γ'` (L6652). -/
def IsCoarse (g : StepGrid) (T : Periods G) (T' : Periods G') : Prop :=
  ∀ x, T.proj x = 0 ↔ ∃ Y, T'.proj Y = 0 ∧ x = g.mat *ᵥ Y

/-- The block of a site of the torus. -/
def blockOf (g : StepGrid) (T : Periods G) (T' : Periods G') (x : G) : G' :=
    T'.proj (g.index (T.lift x))

/-- The site with offset `k` in the block with index `Y`. -/
def siteOf (g : StepGrid) (T : Periods G) (T' : Periods G') (Y : G') (k : Lattice) : G :=
  T.proj (g.mat *ᵥ T'.lift Y + k)

end Periods

/-- The product of two kernels. It is used where the sum converges absolutely; on finite sets it is
the matrix product. -/
noncomputable def kerMul {X Y Z : Type*} (A : X → Y → ℝ) (B : Y → Z → ℝ) (x : X) (z : Z) : ℝ :=
    ∑' y, A x y * B y z

/-- The transposed kernel. -/
def kerT {X Y : Type*} (A : X → Y → ℝ) (y : Y) (x : X) : ℝ := A x y

open Classical in
/-- The identity kernel. -/
noncomputable def kerOne {X : Type*} (x y : X) : ℝ := if x = y then 1 else 0

/-- A kernel of the plane folded onto a torus: the rows are lifted, the columns are summed over
their lifts. -/
noncomputable def foldKernel {X X' Y Y' : Type*} (lift : X' → X) (proj : Y → Y') (A : X → Y → ℝ)
    (x : X') (y : Y') : ℝ :=
  ∑' z : {z : Y // proj z = y}, A (lift x) z

/-- Row and column sums of a kernel with weights `exp (a d)` are at most `r` and `c` (L782). -/
abbrev KernelLe {X Y : Type*} (d : X → Y → ℝ) (a : ℝ) (A : X → Y → ℝ) (r c : ℝ) : Prop :=
    Bg.KernelBound d a A r c

end SigmaModel

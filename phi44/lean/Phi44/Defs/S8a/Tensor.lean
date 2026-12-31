module

public import Phi44.Defs.Lattice
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Totals and second moments of tensors on a torus (paper, Section 8.1, lines 1671–1678)

"Let `F` be a tensor with `k ≥ 2` indices on the torus at level `m`, invariant under translations. Its *total* `F̄` is the
sum of `F(0, y₂, …, y_k)` over `y₂, …, y_k`. If `k = 2`, its *second moment* `𝗌(F)` is the sum of `y₁² F(0, y)` over `y`,
where `y₁` is the first coordinate of its shortest representative `ỹ` in `ℤ⁴`. If there are several, we average `y₁²` over
them." (line 1671)

A tensor with `k` indices is a function `(Fin k → TorusSite N) → ℝ`; a tensor with two indices is also a matrix
`Matrix (TorusSite N) (TorusSite N) ℝ`, and the second moment is defined for matrices.

**Shortest representatives.** A lift `ỹ ∈ ℤ⁴` of `y` minimises `|ỹ|² = ∑ⱼ ỹⱼ²` iff every coordinate minimises `|ỹⱼ|`
among the integers `≡ yⱼ (mod N)`, so all shortest representatives have the same `ỹ₁² = (valMinAbs y₁)²` (if `N` is
even and `y₁ = N/2`, the two choices `±N/2` have the same square). Hence the average of `y₁²` over the shortest
representatives is `(ZMod.valMinAbs (y 0))²`, which is the encoding below. The paper's "first coordinate" is the
coordinate `0 : Fin 4`.
-/

@[expose] public section

open Finset

namespace Phi44

variable {N : ℕ} [NeZero N]

/-- A tensor with `k` indices on the torus of side `N` is *invariant under translations* (paper, line 1671). -/
def TensorTranslationInvariant {k : ℕ} (F : (Fin k → TorusSite N) → ℝ) : Prop :=
  ∀ (a : TorusSite N) (y : Fin k → TorusSite N), F (fun i => y i + a) = F y

/-- A matrix on the torus of side `N` is *invariant under translations*: `F(x + a, y + a) = F(x, y)`. -/
def MatrixTranslationInvariant (F : Matrix (TorusSite N) (TorusSite N) ℝ) : Prop :=
  ∀ a x y : TorusSite N, F (x + a) (y + a) = F x y

/-- A matrix on the torus *has the symmetries of the lattice* (paper lines 1673, 1963): it is invariant under the
permutations of the coordinates and the reflections of one coordinate, applied to both indices (the translations are
`MatrixTranslationInvariant`). -/
def MatrixLatticeSymmetric (F : Matrix (TorusSite N) (TorusSite N) ℝ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin 4)) (x y : TorusSite N), F (x ∘ σ) (y ∘ σ) = F x y) ∧
  ∀ (k : Fin 4) (x y : TorusSite N), F (Function.update x k (-x k)) (Function.update y k (-y k)) = F x y

/-- The *total* `F̄ = ∑_{y₂,…,y_{k+1}} F(0, y₂, …, y_{k+1})` of a tensor with `k + 1` indices (paper, line 1671). -/
noncomputable def tensorTotal {k : ℕ} (F : (Fin (k + 1) → TorusSite N) → ℝ) : ℝ :=
  ∑ y : Fin k → TorusSite N, F (Fin.cons 0 y)

/-- The *total* `F̄ = ∑_y F(0, y)` of a matrix (a tensor with two indices; paper, line 1671). -/
noncomputable def matrixTotal (F : Matrix (TorusSite N) (TorusSite N) ℝ) : ℝ :=
  ∑ y, F 0 y

/-- The square `ỹ₁²` of the first coordinate of a shortest representative `ỹ ∈ ℤ⁴` of the site `y`, averaged over the
shortest representatives (paper, line 1671); all of them have the same `ỹ₁²` (module docstring). -/
def firstCoordSq (y : TorusSite N) : ℝ :=
  ((y 0).valMinAbs : ℝ) ^ 2

/-- The *second moment* `𝗌(F) = ∑_y ỹ₁² F(0, y)` of a matrix on the torus (paper, line 1671). -/
noncomputable def secondMoment (F : Matrix (TorusSite N) (TorusSite N) ℝ) : ℝ :=
  ∑ y, firstCoordSq y * F 0 y

/-- The second moment `𝗌(F) = ∑_{y ∈ ℤ⁴} y₁² F(0, y)` of a convolution on `ℤ⁴` with the kernel `F(0, ·)` (paper lines 1671,
1740), a `tsum`: a statement that reads it asserts its summability. -/
noncomputable def secondMomentZ4 (F : Site → ℝ) : ℝ :=
  ∑' y : Site, (y 0 : ℝ) ^ 2 * F y

/-- Check of the definition: the total of a tensor with two indices, read as a matrix, is the matrix total. -/
theorem tensorTotal_two (F : Matrix (TorusSite N) (TorusSite N) ℝ) :
    tensorTotal (k := 1) (fun y => F (y 0) (y 1)) = matrixTotal F := by
  unfold tensorTotal matrixTotal
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (TorusSite N)) _ _ (fun _ => rfl)

omit [NeZero N] in
/-- Check of the definition: the shortest representative of the origin is the origin. -/
@[simp] theorem firstCoordSq_zero : firstCoordSq (0 : TorusSite N) = 0 := by
  simp [firstCoordSq]

/-- Check of the definition: `ỹ₁²` is the least square of an integer lift of `y₁`. -/
theorem firstCoordSq_le (y : TorusSite N) (z : ℤ) (hz : (z : ZMod N) = y 0) :
    firstCoordSq y ≤ (z : ℝ) ^ 2 := by
  unfold firstCoordSq
  have h : (y 0).valMinAbs.natAbs ≤ z.natAbs :=
    ZMod.natAbs_min_of_le_div_two N _ _ (by rw [ZMod.coe_valMinAbs, hz]) (ZMod.natAbs_valMinAbs_le _)
  have h' : |((y 0).valMinAbs : ℝ)| ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2

end Phi44

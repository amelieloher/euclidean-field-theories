module

public import SigmaModel.Defs.Spins
public import SigmaModel.Statements.Bg.Kernels.TorusFourier

/-!
# b.lattice, b.torus-paths, b.torus-green, b.cell-poincare, b.plane-heat

Integer vectors and finite rectangular tori use the existing kernel and spin carriers.
The map `reduceSite` gives their common coordinate convention.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- Coordinate reduction, including the map to the spin carrier of the plane. -/
def reduceSite (t w : ℕ) : Lattice →+ Site t w where
  toFun x := ((x 0 : ZMod t), (x 1 : ZMod w))
  map_zero' := by simp
  map_add' x y := by simp

/-- Centered representatives, using the same tie convention as `torusMomentum`. -/
def centeredSite {t w : ℕ} (x : Site t w) : Lattice :=
  ![x.1.valMinAbs, x.2.valMinAbs]

/-- Euclidean size of an integer vector. -/
noncomputable def latticeRadius (x : Lattice) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => (x i : ℝ)) : Amb 2)‖

/-- The two coordinate vectors on the lattice. -/
def latticeStep (i : Fin 2) : Lattice := Pi.single i 1

/-- The four signed coordinate vectors, with the positive sign at `true`. -/
def signedStep (u : Fin 2 × Bool) : Lattice :=
  if u.2 then latticeStep u.1 else -latticeStep u.1

/-- An axis-parallel half-open square on the continuum plane. -/
def planeCell (x : Amb 2) (h : ℝ) : Set (Amb 2) :=
  {y | ∀ i, x i ≤ y i ∧ y i < x i + h}

/-- The cell of side `h` at the integer offset `z` from an origin. -/
def gridCell (a : Amb 2) (h : ℝ) (z : Lattice) : Set (Amb 2) :=
  planeCell (a + h • WithLp.toLp 2 (fun i => (z i : ℝ))) h

/-- The positive nearest-neighbour Laplacian symbol, normalized to `|p|²` near zero. -/
noncomputable def latticeOmega (p : Fin 2 → ℝ) : ℝ :=
  ∑ i, 4 * Real.sin (p i / 2) ^ 2

/-- Counting-normalized Green row with the zero Fourier mode omitted. -/
noncomputable def torusGreen {t w : ℕ} [NeZero t] [NeZero w] (x : Site t w) : ℝ :=
  ((t : ℝ) * (w : ℝ))⁻¹ *
    ∑ k ∈ Finset.univ.erase (0 : Site t w), (rectWave k x).re / latticeOmega (torusMomentum k)

/-- Matrix of the two positive bond differences. -/
def siteGradient (t w : ℕ) : Matrix (Site t w × Fin 2) (Site t w) ℝ :=
  fun e y => (if y = e.1 + step t w e.2 then 1 else 0) - if y = e.1 then 1 else 0

/-- Sum of the squares of the four signed Green increments at a site. -/
noncomputable def greenEnergy {G : Type*} [Add G] (q : Lattice → G)
    (g : G → ℝ) (x : G) : ℝ :=
  ∑ u : Fin 2 × Bool, (g (x + q (signedStep u)) - g x) ^ 2

end SigmaModel.Bg

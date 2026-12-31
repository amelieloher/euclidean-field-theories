module

public import SigmaModel.Defs.Range.Heat

/-!
# x.range.bond, x.range.bond-heat (P2:L6375–6379, L6391, L6427–6437)
The positive spatial heat is the Poisson series of the nearest-neighbour
averaging operator, on finite cyclic grids. Its convergence and comparison
with the infinite one-dimensional kernel are in the lattice heat statement.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

noncomputable section

/-- The two differences of delta arrays, on opposite edges of a unit square. -/
def relaxBondF (R : ℕ) (x : Site R R) : ℝ :=
  (if x = 0 then 1 else 0) - (if x = step R R 1 then 1 else 0)

/-- The horizontal translate of the first difference. -/
def relaxBondG (R : ℕ) (x : Site R R) : ℝ :=
  relaxBondF R (x - step R R 0)

/-- One step of simple random walk on the square lattice. -/
def relaxBondAverage {R : ℕ} (f : Site R R → ℝ) (x : Site R R) : ℝ :=
  (∑ i : Fin 2, (f (x + step R R i) + f (x - step R R i))) / 4

/-- Spatial heat (e^{-t\Delta}), for t≥0. -/
def relaxBondHeat {R : ℕ} (t : ℝ) (f : Site R R → ℝ) (x : Site R R) : ℝ :=
  Real.exp (-4 * t) * ∑' j : ℕ,
    (4 * t) ^ j / (j.factorial : ℝ) * (relaxBondAverage^[j]) f x

/-- One-dimensional infinite walk heat kernel, Fourier formula. -/
def relaxBondLineHeat (t : ℝ) (j : ℤ) : ℝ :=
  (∫ θ in -Real.pi..Real.pi,
    Real.exp (-2 * t * (1 - Real.cos θ)) * Real.cos (j * θ)) / (2 * Real.pi)

/-- Finite spatial cross pairing k_R(t). -/
def relaxBondK (R : ℕ) [NeZero R] (t : ℝ) : ℝ :=
  ∑ x, relaxBondG R x * relaxBondHeat t (relaxBondF R) x

/-- The infinite-grid limit k(t), P2:L6436. -/
def relaxBondKLimit (t : ℝ) : ℝ :=
  2 * relaxBondLineHeat t 1 * (relaxBondLineHeat t 0 - relaxBondLineHeat t 1)

/-- The linear spin array V(φ), P2:L6377. -/
def relaxBondV {R n : ℕ} [NeZero R] (β : ℝ) (f : Site R R → ℝ)
    (q : Config (Site R R) n) : Amb n :=
  √β • ∑ x, f x • (q x : Amb n)

/-- Squared norm of the linear spin array as a continuous observable. -/
def relaxBondEnergy {R n : ℕ} [NeZero R] (β : ℝ) (f : Site R R → ℝ) :
    C(Config (Site R R) n, ℂ) where
  toFun q := (‖relaxBondV β f q‖ ^ 2 : ℝ)
  continuous_toFun := by
    unfold relaxBondV
    fun_prop

/-- Centred bond energy W(φ) in the L² of the finite spin law. -/
def relaxBondW {R n : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (β : ℝ) (f : Site R R → ℝ) : FunL2 μ :=
  ContinuousMap.toLp 2 μ ℂ (relaxBondEnergy β f) -
    Lp.const 2 μ (∫ q, relaxBondEnergy β f q ∂μ)

/-- Linear spin cross pairing A_β(t) of P2:L6427. -/
def relaxBondA {R n : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    (β t : ℝ) : ℝ :=
  ∫ q, ⟪relaxBondV β (relaxBondG R) q,
    relaxBondV β (relaxBondHeat t (relaxBondF R)) q⟫_ℝ ∂μ

/-- Bond energy heat pairing C_β(t) of P2:L6427 (scaled time t/β). -/
def relaxBondC {R n : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (β t : ℝ) : ℝ :=
  (⟪relaxBondW μ β (relaxBondG R),
    heat μ (t / β) (relaxBondW μ β (relaxBondF R))⟫_ℂ).re

end

end SigmaModel

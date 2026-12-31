module

public import SigmaModel.Statements.Bg.Kernels.ContourShift
public import SigmaModel.Statements.Bg.Kernels.Periodization

/-!
# b.contour-shift, from kernels to symbols

Users are `l.obs.isometry` (L975–L993), `l.drift.finite` (L2310–L2332) and the inclined edge lift
(L6777–L6804).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- An exponentially summable kernel is the coefficient family of a strip symbol. -/
def KernelSymbol.Stmt : Prop :=
  ∀ (a B : ℝ), 0 < a → ∀ K : Lattice → ℂ,
    let size := fun x : Lattice => ∑ μ, |(x μ : ℝ)|
    Summable (fun x => Real.exp (a * size x) * ‖K x‖) →
    (∑' x, Real.exp (a * size x) * ‖K x‖) ≤ B →
    let f := fun p : Fin 2 → ℂ => ∑' x, K x * latticeWave p x
    StripSymbol a B f ∧ (∀ p ∈ momentumStrip a, Summable fun x => ‖K x * latticeWave p x‖) ∧
      planeCoeff (fun q => f (fun μ => (q μ : ℂ))) = K

/-- The symbol of a cell product is the product of the symbols. -/
def CellProductSymbol.Stmt : Prop :=
  ∀ (ι κ η : Type) [Fintype κ] (K : ι → κ → Lattice → ℂ) (J : κ → η → Lattice → ℂ) (p : Fin 2 → ℂ),
    (∀ i k, Summable fun z => ‖K i k z * latticeWave p z‖) →
    (∀ k j, Summable fun z => ‖J k j z * latticeWave p z‖) →
    ∀ i j, (∑' z, cellProduct K J i j z * latticeWave p z) =
      ∑ k, (∑' z, K i k z * latticeWave p z) * ∑' z, J k j z * latticeWave p z

end SigmaModel.Bg

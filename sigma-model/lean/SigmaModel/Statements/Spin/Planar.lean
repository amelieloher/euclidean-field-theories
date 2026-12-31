module

public import SigmaModel.Defs.Spin.Amplitude
public import SigmaModel.Statements.Obs.Trace
public import SigmaModel.Statements.Bg.Kernels.PlaneFourier

/-!
# The planar variance decomposition

x.s89.minus-norm (L3647–L3650), u.s89.planar-sum (L3789–L3794, proof
L3785–L3794). All rows are planar. `TraceRows` supplies their absolute
first moments and `Bg.PlaneFourier` supplies the normalized Fourier convention.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- V_i of L3668, on the plane. The same compositions give its periodic version. -/
def spinPlanarCov (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (i : ℕ)
    (x y : Lattice) : ℝ :=
  kerMul (kerMul (predChain g C 0 i) (C i)) (kerT (predChain g C 0 i)) x y

/-- u of L3789. The finite sum is over the microscopic coefficients. -/
def spinPlanarRow (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (i : ℕ)
    (c : Lattice →₀ ℂ) (y : Lattice) : ℂ :=
  c.sum fun x a => a * (predChain g C 0 i x y : ℂ)

/-- The partial Fourier transform of an absolutely summable complex row. -/
def spinRowFourier (u : Lattice → ℂ) (p : Fin 2 → ℝ) : ℂ :=
  ∑' y, u y * Bg.latticeWave (fun μ => -(p μ : ℂ)) y

/-- x.s89.minus-norm, L3647–L3650, used at L3791 and L5660. The zero-mass
Fourier numerator vanishes at the origin to first order, giving integrability. -/
def SpinMinusIntegrable.Stmt : Prop :=
  ∀ c : Lattice →₀ ℂ, c.sum (fun _ a => a) = 0 →
    IntegrableOn (spinFourierEnergy latticeSymbol (spinFourier c)) Bg.unitMomentumCube

/-- u.s89.planar-sum, L3789–L3794. Inputs: `TraceRows`, `Covariance`,
`PlaneFourier`, `SpinMinusIntegrable`. The input form is the nearest-neighbour form.
Absolute summability of the row follows from the weighted row sums, so its Fourier
transform is defined. Both integrals are on the unit cube. -/
def SpinPlanarDecomposition.Stmt : Prop :=
  ∀ (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
    (A : ℕ → ℝ) (F : FormClass), κ 0 = laplaceForm → IsFreeTower g κ C →
    (∀ i, (g i).IsRegular A ∧ IsForm F (κ i)) →
    ∀ a K : ℝ, 0 < a → (∀ i x, StarLe a (ancestor g 0 x i) (predChain g C 0 i x) K) →
    ∀ (c : Lattice →₀ ℂ), c.sum (fun _ a => a) = 0 → ∀ m : ℕ,
      let u := spinPlanarRow g C m c
      let rest := spinFourierEnergy (formSymbol (κ m)) (spinRowFourier u)
      Summable (fun y => ‖u y‖) ∧ HasSum u 0 ∧ IntegrableOn rest Bg.unitMomentumCube ∧
      spinMinusSq c =
        (∑ i ∈ Finset.range m,
          (c.sum fun x a => c.sum fun y b => (a * (star b) * (spinPlanarCov g C i x y : ℂ))).re) +
        ∫ p in Bg.unitMomentumCube, rest p

/-- u.s89.planar-sum, L3794. The first absolute moment is enough for the remainder
at zero mass, including the zero row. Input: ellipticity in `IsForm` and `PlaneFourier`. -/
def SpinPlanarRemainder.Stmt : Prop :=
  ∀ (F : FormClass), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (κ : Lattice → ℝ), IsForm F κ → ∀ (o : Lattice) (u : Lattice → ℂ) (A : ℝ),
    0 ≤ A → Summable (fun y => ‖u y‖) → HasSum u 0 →
    (∀ S : Finset Lattice, ∑ y ∈ S, euclNorm (y - o) * ‖u y‖ ≤ A) →
    let f := spinFourierEnergy (formSymbol κ) (spinRowFourier u)
    IntegrableOn f Bg.unitMomentumCube ∧ (∫ p in Bg.unitMomentumCube, f p) ≤ C * A ^ 2

end

end SigmaModel

module

public import SigmaModel.Statements.Bg.Lattice.TorusGreen
public import SigmaModel.Statements.Bg.Lattice.Poisson

/-!
# b.torus-green, comparison with the plane

`u.s67.green-square` uses the differentiated Fourier estimates at L2578–L2598.
It then sums the fourth powers and extracts the logarithm at L2586–L2610.
The coefficient in the last statement is fixed because L2553 and L2622 multiply
the energy square by the area and divide by sixteen.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- The plane Green integral with the value at zero subtracted in the numerator.
This is a normalized Brillouin-zone integral. -/
noncomputable def planeGreenIntegrand (x : Lattice) (u : Fin 2 → ℝ) : ℝ :=
  let p := fun i => 2 * Real.pi * u i
  (Real.cos (∑ i, p i * (x i : ℝ)) - 1) / latticeOmega p

/-- Plane Green function with value zero at the origin. -/
noncomputable def planeGreen (x : Lattice) : ℝ :=
  ∫ u in unitMomentumCube, planeGreenIntegrand x u

/-- Composition of signed coordinate differences. -/
def greenDiff : List (Fin 2 × Bool) → (Lattice → ℝ) → Lattice → ℝ
  | [], g => g
  | u :: us, g => fun x => greenDiff us g (x + signedStep u) - greenDiff us g x

/-- The bound depends only on the number of differences. The centered representatives
avoid summing the comparison outside the central fundamental domain. As in L2578,
the plane integral is convergent after the origin subtraction. -/
def GreenDifferenceBounds.Stmt : Prop :=
  (∀ x, IntegrableOn (planeGreenIntegrand x) unitMomentumCube) ∧
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (us : List (Fin 2 × Bool)), us.length = k →
      (∀ x, |greenDiff us planeGreen x| ≤ C / (1 + latticeRadius x) ^ k) ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ x : Site s s,
        let z := centeredSite x
        let gs := fun y => torusGreen (reduceSite s s y)
        |greenDiff us gs z| ≤ C / (1 + latticeRadius z) ^ k ∧
        |greenDiff us (fun y => gs y - planeGreen y) z| ≤ C / (s : ℝ) ^ k

/-- The constants are universal. The angular coefficient and the constant offset
hold for either sign on either coordinate at L2595–L2598. -/
def GreenGradientAsymptotics.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (u : Fin 2 × Bool) (x : Lattice), 1 ≤ latticeRadius x →
      let R := latticeRadius x
      let q : ℝ := ∑ i, (signedStep u i : ℝ) * (x i : ℝ)
      |greenDiff [u] planeGreen x + q / (2 * Real.pi * R ^ 2)| ≤ C / R ^ 2 ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s → R ≤ (s : ℝ) / 4 →
        let gs := fun y => torusGreen (reduceSite s s y)
        |greenDiff [u] (fun y => gs y - planeGreen y) x -
          (q / (2 * (s : ℝ) ^ 2) + 1 / (4 * (s : ℝ) ^ 2))| ≤
          C * (1 + R) ^ 2 / (s : ℝ) ^ 3

/-- The fixed-edge fourth-power comparison at L2586–L2591 and the energy-square
asymptotic at L2600–L2610. The bounds have universal constants.
The plane edge kernel uses a backward row difference, as does `D * G * Dᵀ`. -/
def GreenEnergyAsymptotics.Stmt : Prop :=
  let Pplane := greenEnergy id planeGreen
  let Cplane := fun (i : Fin 2) (f : Lattice × Fin 2) =>
    greenDiff [(i, false), (f.2, true)] planeGreen f.1
  Summable (fun x => Pplane x ^ 2) ∧
  (∀ i, Summable (fun f => Cplane i f ^ 4)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s], 3 ≤ s →
    let T := Site s s
    let D := siteGradient s s
    let G : Matrix T T ℝ := fun x y => torusGreen (y - x)
    let P := greenEnergy (reduceSite s s) (torusGreen : T → ℝ)
    (∀ e, |(∑ f, (D * G * Dᵀ) e f ^ 4) - ∑' f, Cplane e.2 f ^ 4| ≤ C / (s : ℝ) ^ 2) ∧
    |(∑ x : T, P x ^ 2) - (∑' x, Pplane x ^ 2) +
      2 * Real.log s / (Real.pi ^ 2 * (s : ℝ) ^ 2)| ≤ C / (s : ℝ) ^ 2

end SigmaModel.Bg

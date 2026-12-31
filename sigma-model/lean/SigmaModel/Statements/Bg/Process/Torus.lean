module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Process.Gibbs
public import SigmaModel.Statements.Bg.Process.Path
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-!
# u.s1719.process-exists, u.model.process-exists

First clause of TheoremG.Stmt, serving t.field at L515–L523, with the
stationary path of L225–L226 and L8087. Use the bond energy of L203–L209,
as in torusEnergy, with R ≥ 3 and β > 0. Its ambient extension is the
same sum of squared Euclidean chord lengths, hence a quadratic polynomial.

`SphereCalculus` and `RotationIBPComplex` identify the generator on smooth tests with the negative graph
generator; `ModelClosable`, `ModelHeatSemigroup` and `ModelHeatGenerator` (Statements/Model) give the semigroup of the
closed form and its right derivative. `SpinGibbsHeat` gives the Feller semigroup and its agreement with the
form, `FellerKernel` and `ContinuousKernelPath` the path law. Starting the continuous path in `torusLaw` gives the
`iterHeat` identity by induction on the list of tests.

`LangevinReversal` is the reversal of a finite window for every process with `IsLangevin` (L8087).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.Bg

/-- Existence on every square torus in the setting of the paper. -/
def TorusProcessExists.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (β : ℝ) (R : ℕ) [NeZero R], 0 < β → 3 ≤ R →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (q : ℝ≥0 → Ω → Config (Site R R) n),
        IsProbabilityMeasure P ∧ IsLangevin β R P q

/-- Reversal of a finite window for every stationary diffusion on a torus (L8087), from the self-adjointness of
`heat` and `heat 1 = 1` in the finite-dimensional laws of `IsLangevin`. Sort the times; `heat` commutes with complex
conjugation since the graph of the gradient does (`SpectrumIntertwining`). -/
def LangevinReversal.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ β : ℝ, 0 < β →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (T : ℝ≥0) (m : ℕ) (t : Fin m → ℝ≥0) (f : Fin m → C(Config (Site R R) n, ℂ)), (∀ i, t i ≤ T) →
      ∫ o, (∏ i, f i (q (t i) o)) ∂P = ∫ o, (∏ i, f i (q (T - t i) o)) ∂P

end SigmaModel.Bg

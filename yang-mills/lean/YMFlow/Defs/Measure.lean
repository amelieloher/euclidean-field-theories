/-
Wilson's law follows the conventions of OpenAI's `YM/Wilson/Law.lean` (Apache License 2.0); no code is
copied from there.
-/
module

public import YMFlow.Defs.Field
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Laws of fields on a torus: Haar product, energy, Wilson's action, law and energy

sections/01-results.tex:5-9 (e.wilson): "$\dd\mu(U)\propto\exp\big(-\beta\sum_{p}\rho(U(p))\big)\prod_{e}\dd U_e$
... The sum is over the plaquettes~$p$ ... $\mathrm dU_e$ is the Haar probability measure."
sections/02-construction.tex:38: "When the law of a field has a positive continuous density with respect to
the product of Haar measures, we write the density as $\exp(-H)$ and call $H$ the energy. For
Wilson's law it is $\beta\sum_p\rho(U(p))$ up to a constant."

Laws are measures on the finite product `Field (Torus L) (SU N)`. The same definitions serve
`Construction` and the theorems. Proved here, because the infinite-volume limit
(`Defs/Correlation.lean`) needs it: the Haar measure, its product and Wilson's law are probability
measures, for every real `β`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

variable {N : ℕ}

/-- The product of the Haar probability measures over the links of the torus of side `L`
(sections/01-results.tex:9, "$\prod_e\dd U_e$"). -/
def haarField (L : ℕ+) : Measure (Field (Torus L) (SU N)) :=
  Measure.pi fun _ => haarSU N

/-- `H` is the energy of the law `μ`: `H` is continuous and `μ` has the density `exp(-H)` with
respect to the product of Haar measures (sections/02-construction.tex:38). The normalising constant is part
of `H`. -/
def IsEnergy {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) (H : Field (Torus L) (SU N) → ℝ) :
    Prop :=
  Continuous H ∧ μ = (haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (-H U))

/-- Wilson's action `∑_p ρ(U(p))`, every plaquette once (sections/01-results.tex:7). -/
def wilsonAction {L : ℕ+} (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p : Plaq (Torus L), rho (hol U p)

/-- Wilson's law (e.wilson) with coupling `β` on the torus of side `L` (sections/01-results.tex:5-9): the
Haar product tilted by `-β ∑_p ρ(U(p))`, i.e. with density
`exp(-β ∑_p ρ(U(p))) / ∫ exp(-β ∑_p ρ)`. The integral is positive and finite for every real `β`
(`integrable_wilsonWeight` below), so Mathlib's convention for a non-integrable density is not used. -/
def wilsonLaw (L : ℕ+) (β : ℝ) : Measure (Field (Torus L) (SU N)) :=
  (haarField L).tilted fun U => -(β * wilsonAction U)

/-- Wilson's energy, normalised: `β ∑_p ρ(U(p)) + log ∫ exp(-β ∑_p ρ)`, the energy of `wilsonLaw L β`
(sections/02-construction.tex:38, "For Wilson's law it is $\beta\sum_p\rho(U(p))$ up to a constant"). The
integral is positive; that this is the energy of `wilsonLaw L β` is proved in `lean/tests/Tests.lean`
(`isEnergy_wilsonEnergy`). -/
def wilsonEnergy (L : ℕ+) (β : ℝ) (U : Field (Torus L) (SU N)) : ℝ :=
  β * wilsonAction U +
    Real.log (∫ V : Field (Torus L) (SU N), Real.exp (-(β * wilsonAction V)) ∂haarField L)

/-! ## Probability measures -/

/-- `haarSU N` is a probability measure. -/
theorem isProbabilityMeasure_haarSU (N : ℕ) : IsProbabilityMeasure (haarSU N) := by
  refine ⟨?_⟩
  have h := Measure.haarMeasure_self (G := SU N)
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (SU N)))
  simpa [haarSU] using h

/-- The product of the Haar measures is a probability measure. -/
theorem isProbabilityMeasure_haarField (N : ℕ) (L : ℕ+) :
    IsProbabilityMeasure (haarField (N := N) L) := by
  haveI := isProbabilityMeasure_haarSU N
  unfold haarField
  infer_instance

/-- `ρ` is continuous on `SU(N)`. -/
theorem continuous_rho (N : ℕ) : Continuous (rho : SU N → ℝ) := by
  unfold rho
  exact continuous_const.sub
    ((Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)).div_const _)

/-- Wilson's action is a continuous function of the field on a torus. -/
theorem continuous_wilsonAction (N : ℕ) (L : ℕ+) :
    Continuous (wilsonAction : Field (Torus L) (SU N) → ℝ) := by
  unfold wilsonAction hol
  refine continuous_finsetSum _ fun p _ => (continuous_rho N).comp ?_
  fun_prop

/-- The weight `exp(-β ∑_p ρ(U(p)))` is integrable for the product of Haar measures. -/
theorem integrable_wilsonWeight (N : ℕ) (L : ℕ+) (β : ℝ) :
    Integrable (fun U : Field (Torus L) (SU N) => Real.exp (-(β * wilsonAction U)))
      (haarField L) := by
  haveI := isProbabilityMeasure_haarField N L
  exact (Real.continuous_exp.comp (continuous_neg.comp
    (continuous_const.mul (continuous_wilsonAction N L)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Wilson's law is a probability measure, for every real `β` (the weight is integrable, so
Mathlib's convention for a non-integrable tilt is not used). -/
theorem isProbabilityMeasure_wilsonLaw (N : ℕ) (L : ℕ+) (β : ℝ) :
    IsProbabilityMeasure (wilsonLaw (N := N) L β) := by
  haveI := isProbabilityMeasure_haarField N L
  exact isProbabilityMeasure_tilted (integrable_wilsonWeight N L β)

end YMFlow

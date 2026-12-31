module

public import SigmaModel.Statements.Bg.Process.Dyson
public import SigmaModel.Statements.Bg.Process.Polynomial
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# b.sphere-heat

The Gibbs semigroup on continuous functions, and its agreement with the semigroup of the closed form on L²
(L218–L226, L460–L462). With `W = ΔV/2 - |∇V|²/4` the conjugated generator is `Δ + W`; the shifted potential is
nonnegative, which gives positivity. The comparison with the form takes place directly in L².
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ContDiff

namespace SigmaModel.Bg

noncomputable section

/-- P is the free semigroup, Q its bounded perturbation, H a semigroup on another space, J a map between the spaces. If
the generators correspond on a dense space D which the free semigroup preserves, then J intertwines H and Q. The
perturbed semigroup need not preserve D. Differentiate H(t-s) J P(s) f and use Duhamel's formula for Q. -/
def ProcessPerturbedAgreement.Stmt : Prop :=
  ∀ {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P Q : ℝ≥0 → E →L[ℝ] E) (H : ℝ≥0 → Y →L[ℝ] Y) (J : E →L[ℝ] Y) (W : E →L[ℝ] E) (w : ℝ)
    (D : Submodule ℝ E),
    0 ≤ w → IsProcessC0 E P → IsProcessC0 E Q → IsProcessC0 Y H →
    (∀ t, ‖P t‖ ≤ 1) → (∀ t : ℝ≥0, ‖Q t‖ ≤ Real.exp (w * t) ∧ ‖H t‖ ≤ Real.exp (w * t)) →
    Dense (D : Set E) → (∀ t f, f ∈ D → P t f ∈ D) →
    (∀ f ∈ D, ∃ g, HasProcessGenerator P f g ∧ HasProcessGenerator Q f (g + W f) ∧
      HasProcessGenerator H (J f) (J (g + W f))) →
    ∀ t f, H t (J f) = J (Q t f)

/-- A real continuous test as an element of the complex L². -/
def continuousToL2 {ι : Type*} [Fintype ι] {n : ℕ} (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    C(Config ι n, ℝ) →L[ℝ] Lp ℂ 2 μ :=
  (Complex.ofRealCLM.compLpL 2 μ).comp (ContinuousMap.toLp (E := ℝ) 2 μ ℝ)

/-- The Gibbs semigroup and its identification in one step. `H` is the semigroup of the closed form on L², given by
its generator on smooth tests. The first clause gives the Feller semigroup, the second the fourth moment for
continuous paths, the third the agreement. -/
def SpinGibbsHeat.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ),
    0 < n → ∀ V : (ι → Amb n) → ℝ, ContDiff ℝ ∞ V →
    ∀ (μ : Measure (Config ι n)) [IsProbabilityMeasure μ], μ = spinEnergyLaw V →
    ∀ H : ℝ≥0 → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ, IsProcessC0 (Lp ℂ 2 μ) H → (∀ t, ‖H t‖ ≤ 1) →
      (∀ (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ ∞ F) (G : C(Config ι n, ℝ)),
        (∀ q, G q = spinDiffusionGen V F (ambientConfig q)) →
          HasProcessGenerator H (continuousToL2 μ (onSpins F hF.continuous)) (continuousToL2 μ G)) →
      ∃ P : ℝ≥0 → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ), IsProcessFeller P ∧
        (∃ M : ℝ≥0, ∀ h q, P h (processFourthTest q) q ≤ (M : ℝ) * (h : ℝ) ^ 2) ∧
        ∀ t f, H t (continuousToL2 μ f) = continuousToL2 μ (P t f)

end

end SigmaModel.Bg

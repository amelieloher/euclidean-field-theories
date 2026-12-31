module

public import SigmaModel.Statements.FieldLimit.Coupling
public import SigmaModel.Statements.FieldLimit.Increments
public import SigmaModel.Statements.Field.Rates
public import SigmaModel.Statements.Field.LimitPaths
public import SigmaModel.Statements.Field.SpinPaths
public import SigmaModel.Statements.Bg.Laws.PathCalculus

/-! # u.s1719.sobolev-bound and p.field.rate (L8263–L8306) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal ENNReal SchwartzMap

namespace SigmaModel

/-- p.field.rate (L8268–L8277), interpolation of paths from a jointly coupled
finite time grid. Apply `Bg.PathModulus.Stmt` with `p = 32` and `q = 8`,
the increment estimates coordinatewise, and `Bg.CoupledWithinCalculus.Stmt`.
The supplied path measurability permits transport of the couplings.
The limit's fixed-time evaluations agree almost surely simultaneously on the grid. -/
def FieldProfilePathCoupling.Stmt : Prop :=
  FieldCoupling.Stmt → FieldIncrements.Stmt → FieldLimitMoments.Stmt →
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T A : ℝ, 0 < T → 0 < A →
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
    ∀ (k : ℕ) (K : ℝ) (f : Fin k → E2 → ℝ), IsFieldProfiles A K f →
    ∀ (X : Ω → ProfilePath n k T) (Y : Ω' → ProfilePath n k T),
      (∀ o t i c, X o t (i, c) = fieldAnchoredValue β r B h (f i) (fun u => q u o) t c) →
      IsLimitProfilePath P' E W h f Y →
      AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P →
      AEMeasurable (fun o => (E o, Y o)) P' →
      CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o))
        (P'.map fun o => (E o, Y o)) (C * K * (k : ℝ) ^ (5 / 4 : ℝ) *
          fieldMin r B ^ (-(1 / 256 : ℝ)))

/-- u.s1719.sobolev-bound (L8280–L8297), the spin field's strong norm.
Use `FieldIncrementValues.Stmt`, `FieldIncrements.Stmt`,
`Bg.CellCutoffVariation.Stmt`, `Bg.PathModulus.Stmt` and
`Bg.DyadicNegativeSobolev.Stmt` on the normalized cell indicators.
`Bg.BesselLocalize.Stmt` transfers the spatial norm.
The supplied version is measurable by `FieldSpinPaths.Stmt`.
Using the corrected statement removes the logarithm in the strong norm. -/
def FieldSpinSobolevBound.Stmt : Prop :=
  FieldIncrements.Stmt → FieldIncrementValues.Stmt →
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T α : ℝ, 0 < T → 0 < α → α < 1 →
    ∀ (χ : E2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ X : Ω → PathSpace n α T, AEMeasurable X P →
      (∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) →
        ∫⁻ o, ‖X o‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C

/-- p.field.rate (L8299–L8304), the finite Fourier factorization used for each
cutoff. Use `Bg.BesselPeriodize.Stmt`, `Bg.BesselLocalCompatibility.Stmt`,
`Bg.CutoffFourierModes.Stmt` and `Bg.FourierTail.Stmt`.
The modes are applied to the cutoff distribution, then reconstructed with
an auxiliary cutoff equal to one near the support of the original cutoff.
The strong and weak versions have the same Schwartz pairings. -/
def FieldFourierCutoff.Stmt : Prop :=
  ∀ (n : ℕ) (α ε T : ℝ), 0 < α → α ≤ ε → 0 < T →
  ∀ (χ : E2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∃ C A : ℝ, 1 ≤ C ∧ 0 < A ∧ ∀ Λ : ℝ, 1 ≤ Λ →
      ∃ (k : ℕ) (f : Fin k → E2 → ℝ) (L : ProfilePath n k T →L[ℝ] PathSpace n ε T),
        IsFieldProfiles A (C * Λ ^ 10) f ∧ (k : ℝ) ≤ C * Λ ^ 2 ∧ ‖L‖ ≤ C ∧
        ∃ (g : Fin k → 𝓢(E2, ℂ)), (∀ i x, (χ x : ℂ) * g i x = (f i x : ℂ)) ∧
        ∀ (X : PathSpace n ε T) (X' : PathSpace n α T) (V : ProfilePath n k T),
          (∀ t, Distribution.IsVanishingOn (fun a : 𝓢(E2, ℂ) => (X t).toDistr a)
            (tsupport χ)ᶜ) →
          (∀ t a, (X t).toDistr a = (X' t).toDistr a) →
          (∀ t i, (X t).toDistr (g i) = toC (WithLp.toLp 2 fun c => V t (i, c))) →
          ‖X - L V‖ ≤ C * Λ ^ (α - ε) * ‖X'‖

/-- p.field.rate (L8299–L8306), coupling of given cutoff versions.
Use the finite reconstruction of `FieldFourierCutoff.Stmt` on both paths and
`FieldProfileRate.Stmt` for the retained coefficients. The companion versions
in the stronger norm are supplied by `FieldSpinPaths.Stmt` and `FieldCutoffPaths.Stmt`.
Pairings coincide by the fixed evaluation identities and by continuity from a
countable dense set of times and tests. Use `Bg.CoupledWithinCalculus.Stmt`
for the triangle inequality. -/
def FieldSobolevPathCoupling.Stmt : Prop :=
  FieldProfileRate.Stmt → FieldFourierCutoff.Stmt →
  FieldSpinSobolevBound.Stmt →
  FieldIncrements.Stmt → FieldIncrementValues.Stmt →
  FieldSpinPaths.Stmt → FieldCutoffPaths.Stmt →
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T : ℝ, 0 < T →
    ∀ ε : ℝ, 0 < ε → ∀ χ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
    ∀ (X : Ω → PathSpace n ε T) (Y : Ω' → PathSpace n ε T),
      (∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) →
      IsLimitPath P' E W h χ Y →
      AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P →
      AEMeasurable (fun o => (E o, Y o)) P' →
      CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o))
        (P'.map fun o => (E o, Y o)) (C * fieldMin r B ^ (-(min 1 ε / 16384)))

end SigmaModel

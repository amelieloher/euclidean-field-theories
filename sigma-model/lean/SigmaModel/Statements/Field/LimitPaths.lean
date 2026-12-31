module

public import SigmaModel.Defs.Field.Paths
public import SigmaModel.Statements.Field.Past
public import SigmaModel.Statements.Bg.Paths.BesselLocal
public import SigmaModel.Statements.Bg.Paths.NegativeSobolev
public import SigmaModel.Statements.Bg.Paths.PathLimit

/-!
# u.s1719.limit-path (L496–L504, L8263–L8266, L8280–L8297)

Continuous modifications use the same white noise as the tested field.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace SigmaModel

/-- u.s1719.limit-path (L8266, L8280–L8297), Gaussian moment estimates.
`FieldPast.Stmt` licenses the evaluations and gives the bounds at distant times.
`FieldLimitLaw.Stmt` gives the Gaussian laws conditional on the direction.
For values, integrate the squared minimum of the L² contraction and the L¹-to-L²
smoothing bound from `Bg.PlaneHeat.Stmt` on the recent interval. -/
def FieldLimitMoments.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (h : E2 → ℝ), IsAnchorWeight h →
    ∀ T ρ : ℝ, 0 < T → 0 < ρ → ∀ m : ℕ, 1 ≤ m →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
      ∀ (f : E2 → ℝ), MemLp f 2 volume → (∀ x, ρ < ‖x‖ → f x = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∀ d : ℝ, 0 ≤ d → t + d ≤ T →
          eLpNorm (fun o => limitField E W h (t + d) f o - limitField E W h t f o)
            (2 * m : ℝ≥0∞) P ≤ ENNReal.ofReal (C * Real.sqrt d) * eLpNorm f 2 volume) ∧
        ∀ s : ℝ, 0 < s → s ≤ 1 → eLpNorm f 1 volume ≤ 1 →
          eLpNorm f 2 volume ≤ ENNReal.ofReal s⁻¹ →
          eLpNorm (limitField E W h t f) (2 * m : ℝ≥0∞) P ≤
            ENNReal.ofReal (C * Real.sqrt (1 + Real.log s⁻¹))

/-- u.s1719.limit-path (L8263–L8266). Finite families of square-integrable tests
with bounded support admit a single continuous version on the supplied space.
`FieldPast.Stmt` and `IsLimitData.measurable_noise` give measurable evaluations.
Apply `FieldLimitMoments.Stmt` and `Bg.PathModification.Stmt`.
The identity holds almost surely for each time, simultaneously in the finite family. -/
def FieldProfilePaths.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
    ∀ (k : ℕ) (f : Fin k → E2 → ℝ), (∀ i, MemLp (f i) 2 volume) →
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ i x, ρ < ‖x‖ → f i x = 0) →
      ∃ Y : Ω → ProfilePath n k T,
        AEMeasurable (fun o => (E o, Y o)) P ∧ IsLimitProfilePath P E W h f Y

/-- u.s1719.limit-path (L8280–L8297), the continuous Sobolev version with the moment bound of
L8293–L8295, which Step 3 (L8299–L8304) uses for the Fourier tail of `χ𝒵`. `C` is chosen before
the realisation.
Use `FieldProfilePaths.Stmt` on dyadic cell tests and `FieldLimitMoments.Stmt` to
sum the differences in the norm of `Bg.DyadicNegativeSobolev.Stmt`; use
`Bg.BesselLocalize.Stmt` to return to the fixed planar norm. Limits of measurable
approximants give path measurability. Testing in the limit uses the L² continuity of
the noise profiles on fixed support from `FieldPast.Stmt` and `Bg.PlaneHeat.Stmt`. -/
def FieldCutoffPaths.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∀ (χ : E2 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
      ∃ Y : Ω → PathSpace n ε T,
        IsLimitPath P E W h χ Y ∧ AEMeasurable (fun o => (E o, Y o)) P ∧
        ∫⁻ o, ‖Y o‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C

end SigmaModel

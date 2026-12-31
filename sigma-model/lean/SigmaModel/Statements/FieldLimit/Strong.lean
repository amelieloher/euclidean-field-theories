module

public import SigmaModel.Statements.FieldLimit.Drift

/-! # e.field.strong and e.field.bracket (L8155–L8168) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace SigmaModel

universe u v

/-- e.field.strong (L8155–L8163), the resolvent correction in the form norm.
Use the weak resolvent identity in `Bg.Spectrum.IsFormCalculus` and its
multiplicative calculus. The source is an L² class. -/
def FieldResolventEnergy.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Bg.Spectrum.IsFormCalculus G P →
    ∀ (T : ℝ), 0 < T → ∀ v : E,
      let f := P (Bg.Spectrum.resolventSymbol T) v
      ∃ d : F, WithLp.toLp 2 (f, d) ∈ G ∧
        ‖f‖ ^ 2 + T * ‖d‖ ^ 2 = ‖P (fieldDualSymbol T) v‖ ^ 2

/-- e.field.strong (L8155–L8164), the strong drift estimate.
`FieldDrift.Stmt` supplies the bound at `f` and `f + Δ f` and
`FieldResolventEnergy.Stmt` gives the form energy. Each function is an
L² class and its gradient is the corresponding graph coordinate. In the field
application `Y` is linear on integrable profiles. Extend that linear map to the
full function space by `LinearMap.exists_extend`, as all profiles read here are integrable. -/
def FieldStrong.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Bg.Spectrum.IsFormCalculus G P →
    ∀ (T : ℝ), 0 < T → ∀ (Y : (E2 → ℝ) →ₗ[ℝ] E) (f : E2 → ℝ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → ContDiff ℝ 4 f →
      (∃ a : E, Bg.Spectrum.IsGenerator G (Y f) a ∧
        ‖P (fieldDualSymbol T) (T • a - Y (fieldLap f))‖ ≤ A) →
      (∃ a : E, Bg.Spectrum.IsGenerator G (Y (f + fieldLap f)) a ∧
        ‖P (fieldDualSymbol T)
          (T • a - Y (fieldLap (f + fieldLap f)))‖ ≤ B) →
      let Z := fieldResolventTest P T Y
      (∃ d : F, WithLp.toLp 2 (Z f - Y f, d) ∈ G ∧
        ‖Z f - Y f‖ ^ 2 + T * ‖d‖ ^ 2 ≤ A ^ 2) ∧
      ∃ a : E, Bg.Spectrum.IsGenerator G (Z f) a ∧ ‖T • a - Z (fieldLap f)‖ ≤ B

/-- e.field.bracket (L8165–L8168). A change of two gradient arrays is controlled
by Cauchy–Schwarz in the Dirichlet energy. Apply `FieldStrong.Stmt` to the
gradient differences and `FieldValueGamma.Stmt` to the original product.
The finite sums are integrable by the four L² hypotheses. -/
def FieldStrongBracket.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ι : Type) [Fintype ι]
    (F F' G G' : Ω → EuclideanSpace ℝ ι),
    MemLp F 2 μ → MemLp F' 2 μ → MemLp G 2 μ → MemLp G' 2 μ →
    eLpNorm (fun q => inner ℝ (F q) (G q) - inner ℝ (F' q) (G' q)) 1 μ ≤
      eLpNorm (F - F') 2 μ * eLpNorm G 2 μ + eLpNorm F' 2 μ * eLpNorm (G - G') 2 μ

end SigmaModel

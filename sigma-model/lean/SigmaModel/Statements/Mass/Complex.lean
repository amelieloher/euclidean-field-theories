module

public import SigmaModel.Statements.Mass.Periods
public import SigmaModel.Statements.Mass.Plane

/-!
# Complex test functions in t.mass.plane and l.mass.sides

The reflection form (e.reflection, L285-L289) has a complex conjugate, so the tests of t.mass.plane
(L6590-L6593) and of l.mass.sides (L6210) may be complex. `MassPlane.Stmt` and `MassSides.Stmt` have
real tests.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace SigmaModel

/-- `MassSupportedAE` for a complex observable. -/
def MassSupportedC {n : ℕ} (μ : Measure (Config (Site 0 0) n)) (A : Set (Site 0 0))
    (F : Config (Site 0 0) n → ℂ) : Prop :=
  ∃ f : Config A n → ℂ, Measurable f ∧ F =ᵐ[μ] fun q => f fun x => q x

/-- `MassInvariantAE` for a complex observable. -/
def MassInvariantC {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    (F : Config (Site 0 0) n → ℂ) : Prop :=
  ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, (fun q => F (rotConfig g q)) =ᵐ[μ] F

/-- `Cov_μ(F,G) = ∫ conj (F - ∫F) (G - ∫G) dμ`. -/
noncomputable def massCovC {Ω : Type*} [MeasurableSpace Ω] (F G : Ω → ℂ) (μ : Measure Ω) : ℂ :=
  ∫ q, conj (F q - ∫ p, F p ∂μ) * (G q - ∫ p, G p ∂μ) ∂μ

/-- `Var_μ F = ∫ |F - ∫F|² dμ`. -/
noncomputable def massVarC {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℂ) (μ : Measure Ω) : ℝ :=
  ∫ q, ‖F q - ∫ p, F p ∂μ‖ ^ 2 ∂μ

/-- `MassSlabBound` for complex observables. -/
def MassSlabBoundC {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    (sector : (Config (Site 0 0) n → ℂ) → Prop) (m : ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ F G : Config (Site 0 0) n → ℂ,
    MemLp F 2 μ → MemLp G 2 μ → sector F → sector G →
    MassSupportedC μ {x | coordInt x.1 ≤ 0} F →
    MassSupportedC μ {x | t ≤ (coordInt x.1 : ℝ)} G →
    ‖massCovC F G μ‖ ≤ Real.exp (-(t * m)) * Real.sqrt (massVarC F μ * massVarC G μ)

/-- t.mass.plane, L6584-L6594, with complex tests: the statement `MassPlane.Stmt` with the two
covariance bounds for all complex `F, G ∈ L²(μ)` of the two half-planes, resp. for the
`O(n)`-invariant ones, with constant one and the same masses. The masses are defined with real
test functions; the transfer form is real and symmetric, so complex tests give the same numbers
(not a separate Lean statement). -/
def MassPlaneComplex.Stmt : Prop :=
  ∀ n : ℕ, ∀ hn : 3 ≤ n, ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β ≥ β₀, ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
      IsDyadicPlaneLimit (by omega : 0 < n) β μ →
      ∃ mAll mInv : ℝ, IsSpinMass μ.1 mAll ∧ IsTransferMass μ.1 (fun _ => True) mAll ∧
        IsTransferMass μ.1 IsOInvariant mInv ∧
        c / rBeta n β ≤ mAll ∧ mAll ≤ mInv ∧ mInv ≤ C / rBeta n β ∧
        MassSlabBoundC μ.1 (fun _ => True) mAll ∧
        MassSlabBoundC μ.1 (MassInvariantC μ.1) mInv

/-- l.mass.sides, L6209-L6214, for a complex test: the statement `MassSides.Stmt` with `F` complex,
with the same order of the constants. -/
def MassSidesComplex.Stmt : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ), 3 ≤ n → ∀ β pressure : ℝ, 0 < β → IsPressure n β pressure →
  ∀ (R P : ℕ) [NeZero R] [NeZero P], 3 ≤ R → 3 ≤ P →
    IsDyadic P → (R : ℝ) / Real.sqrt 2 ≤ P → (P : ℝ) ≤ Real.sqrt 2 * R →
    MassPressureWindow n β pressure C₀ R →
  ∀ (a : Site 0 0) (s : ℕ), 4 * s ≤ R →
  ∀ (F : Config (square a s) n → ℂ), Measurable F → ∀ p : ℝ, 1 ≤ p →
    let g := fun (T : ℕ) => massRead (t := T) (w := T) Subtype.val F
    eLpNorm (g R) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal C * eLpNorm (g P) (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ∧
    eLpNorm (g P) (ENNReal.ofReal p) (torusLaw β P P n) ≤
      ENNReal.ofReal C * eLpNorm (g R) (ENNReal.ofReal (4 * p)) (torusLaw β R R n)

end SigmaModel

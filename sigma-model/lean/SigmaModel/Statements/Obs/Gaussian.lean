module

public import SigmaModel.Defs.Obs.Tangent
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# The tangent integral (paper, L1105-L1154)

p.obs.gaussian. The two printed parts are `TangentIntegral` and `TangentBounds`. `TangentGaussian`
collects the algebra of L1132-L1142, which later proofs use at every spin configuration. The
matrices are arbitrary; the kernels of a step enter only later.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Kronecker

namespace SigmaModel

/-- **The algebra of the tangent covariance** (x.s45.tangent, L1107-L1115, and L1132-L1142). `E_N`
is `N - 𝖧`; `E_T` is `G⁻¹ - ΠAΠ` on tangent fields; the linear terms cancel at `μ`; the determinant
of the radial part is positive. From `Bg.GaussianTangentInverse`, `Bg.GaussianTangentDet`,
`Bg.GaussianStationarySquare`. -/
def TangentGaussian.Stmt : Prop :=
  ∀ (ι ρ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] (n : ℕ) (T : ι → Sph n) (D : Matrix ρ ι ℝ)
    (C : Matrix ι ι ℝ), C.PosDef →
      (∀ x y, (C⁻¹ + radialError C T) x y = C⁻¹ x y * inner ℝ (T x : Amb n) (T y)) ∧
      0 < (1 + C * radialError C T).det ∧
      (∀ z : TangentFields T, ∀ x, ∑ y, (tangentError D C T x y +
          (Dᵀ * D) x y • (tangL (T x : Amb n) ∘L
          tangL (T y : Amb n))) (tang (T y : Amb n) (∑ w, C y w • (z w : Amb n))) = z x) ∧
      ∀ (F : ρ → Amb n) (z : TangentFields T), let μ := tangentMean D C T F
        (∀ x, inner ℝ (T x : Amb n) (μ x) = 0) ∧
        ∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2 +
            fieldForm (tangentError D C T) (fun x => (z x : Amb n)) =
          ∑ r, ‖affineField D F μ r‖ ^ 2 + fieldForm (tangentError D C T) μ +
            fieldForm (fun x y => tangentError D C T x y + (Dᵀ * D) x y • (tangL (T x : Amb n) ∘L
              tangL (T y : Amb n))) (fun x => (z x : Amb n) - μ x)

/-- **The tangent integral** (p.obs.gaussian/identity, L1117-L1124, proof L1131-L1143), with `b =
g⁻²`. `Z` has covariance `𝖢 ⊗ I_n`. The test `φ` is given on ambient fields, which is no
restriction. "Independent columns" is positivity of `D*D`. Both sides are integrable for bounded
measurable `φ`. Uses `TangentGaussian`, `Bg.GaussianDensity`, `Bg.GaussianAffineImage`. -/
def TangentIntegral.Stmt : Prop :=
  ∀ (ι ρ : Type) [Fintype ι] [DecidableEq ι] [Fintype ρ] (n : ℕ) (T : ι → Sph n) (D : Matrix ρ ι ℝ)
    (C : Matrix ι ι ℝ) (F : ρ → Amb n) (b : ℝ) (φ : (ι → Amb n) → ℝ), C.PosDef → (Dᵀ * D).PosDef →
      0 < b → Measurable φ → (∃ B, ∀ z, |φ z| ≤ B) →
        let μ := tangentMean D C T F
        let ν := Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        let lhs := fun z : TangentFields T =>
          Real.exp (-b * (∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2) * φ fun x =>
              (z x : Amb n)
        let rhs := fun Z : ι × Fin n → ℝ => φ (tangentSample T μ (√b)⁻¹ Z) * Real.exp (b *
          (fieldForm (tangentError D C T) (tangentSample T μ (√b)⁻¹ Z) - fieldForm
              (tangentError D C T) μ) / 2)
        (∀ Z x, tangentSample T μ (√b)⁻¹ Z x ∈ Bg.SpinTangent (T x)) ∧ Integrable lhs ∧
            Integrable rhs ν ∧
        ∫ z, lhs z = (2 * Real.pi / b) ^ (((n : ℝ) - 1) * Fintype.card ι / 2) * C.det ^
            (((n : ℝ) - 1) / 2) *
          √(1 + C * radialError C T).det *
          Real.exp (-b * (∑ r, ‖affineField D F μ r‖ ^ 2) / 2) * ∫ Z, rhs Z ∂ν

/-- **Bounds of the three errors** (p.obs.gaussian/bounds, L1125-L1129, proof L1144-L1154). The
threshold depends on `C_*` only, and `C_1 = C_1(C_*)`. The last two lines are the hypotheses of
`Bg.LogDetSeries` and of `Bg.LogDetWalkBudget` with the weight `e^{a length}`; these give the series
of `log det(I + 𝖢E_N)` and its absolute sum per starting site, at most `2 C_1 (s² + ε)`. -/
def TangentBounds.Stmt : Prop :=
  ∀ Cs : ℝ, 0 < Cs → ∃ C₁ ε₀ : ℝ, 0 < C₁ ∧ 0 < ε₀ ∧ ∀ (ι ρ : Type) [Fintype ι] [DecidableEq ι]
      [Fintype ρ] (n : ℕ)
    (T : ι → Sph n) (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (d : ι → ι → ℝ) (a s ε : ℝ), C.PosDef →
      (∀ x y, 0 ≤ d x y) → (∀ x, d x x = 0) → (∀ x y, d x y = d y x) →
          (∀ x y z, d x z ≤ d x y + d y z) →
      0 < a → 0 ≤ s → 0 ≤ ε → s + ε ≤ ε₀ → Bg.KernelBound d (2 * a) (Dᵀ * D) Cs Cs →
      Bg.KernelBound d (2 * a) C Cs Cs → Bg.KernelBound d (2 * a) (Dᵀ * D * C - 1) ε ε →
      (∀ x y, (Dᵀ * D) x y ≠ 0 → ‖(T x : Amb n) - T y‖ ≤ s) →
        Bg.KernelBound d a (radialError C T) (C₁ * (s ^ 2 + ε)) (C₁ * (s ^ 2 + ε)) ∧
        Bg.KernelBound d a (tangentError D C T) (C₁ * (s ^ 2 + ε)) (C₁ * (s ^ 2 + ε)) ∧
        Bg.KernelBound d a (mixedError C T) (C₁ * (s + ε)) (C₁ * (s + ε)) ∧
        Bg.KernelBound d a (C * radialError C T) (C₁ * (s ^ 2 + ε)) (C₁ * (s ^ 2 + ε)) ∧
        C₁ * (s ^ 2 + ε) ≤ 1 / 2

end SigmaModel

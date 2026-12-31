module

public import KPZ.Statements.Weak.Lemmas.Expansion
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Paper 1, Remark 6.7: the first-order density of two positions

The example "two positions" of `paper-weak/sections/06-expansion.tex:70-77` (equation `(e.ex.a)`
at `:72-75`), whose derivation is Remark 6.7 (`r.twopoints`, `06-expansion.tex:363-373`).

Printed text (`06-expansion.tex:70-77`): "The simplest law of positions is that of two positions
drawn independently from `m_1`. It has an expansion of every order (Proposition 6.6 below). Its
coefficient of order zero is `p_1 ⊗ p_1`, the law for the linear equation. The limit of its
coefficient of order one has the density `p_1(y) p_1(z) a(y,z)`, where
`a(y,z) = ∫_1^∞ (p_{2(σ-1)}(y-z) - 2 p_{2σ-1}(y) - 2 p_{2σ-1}(z) + 3 p_{2σ}(0)) dσ`. (e.ex.a)
So, with the right side projected onto the torus, and up to an error of order
`u² + u(ε^θ + L^{-θ})` in total variation, `E[m_1(y) m_1(z)] = p_1(y) p_1(z) (1 + u a(y,z))`."

Remark 6.7 (`06-expansion.tex:363-373`) explains the formula ("The formula is the pair equation
to first order in `u`, followed from the smoothing time `σ = ∞` down to `σ = 1`, with heat kernels
for the densities and, in the limit, a Dirac mass for `w/u`"); it states no further claim.

The claim formalized here is the identification of the limit of the coefficient of order one
(`KPZ.Weak.TwoPoints.Stmt`). The display after "So" follows from it and Proposition 6.6
(`KPZ.Weak.ProductsOfDensities.Stmt`) by the triangle inequality.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak

/-- The kernel `a(y,z)` of `(e.ex.a)` (`paper-weak/sections/06-expansion.tex:72-75`):
`a(y,z) = ∫_1^∞ (p_{2(σ-1)}(y-z) - 2 p_{2σ-1}(y) - 2 p_{2σ-1}(z) + 3 p_{2σ}(0)) dσ`, with the
heat kernel `p_t(x) = (2πt)⁻¹ e^{-|x|²/2t}` of the paper (`KPZ.heatKernel`).

The integral is a Lebesgue integral over `σ > 1`. The integrand is `O(σ⁻²)` for each `y ≠ z`
(each kernel is `1/(4πσ) + O(σ⁻²(1 + |y|² + |z|²))`, `06-expansion.tex:77`), so the Lebesgue
integral is the printed one off the diagonal, a null set; the proof of
`KPZ.Weak.TwoPoints.integrable_twoPointsDensity` bounds `∫∫ p_1(y) p_1(z) ∫_1^∞ |integrand| dσ`. -/
def twoPointsKernel (y z : Plane) : ℝ :=
  ∫ σ in Set.Ioi (1 : ℝ), (heatKernel (2 * (σ - 1)) (y - z) - 2 * heatKernel (2 * σ - 1) y -
    2 * heatKernel (2 * σ - 1) z + 3 * heatKernel (2 * σ) 0)

/-- The density `p_1(y) p_1(z) a(y,z)` of the limit of the coefficient of order one of
`E[m_1^{⊗2}]` (`paper-weak/sections/06-expansion.tex:72`), with `X = (y, z)`. -/
def twoPointsDensity (X : Fin 2 → Plane) : ℝ :=
  heatKernel 1 (X 0) * heatKernel 1 (X 1) * twoPointsKernel (X 0) (X 1)

/-- The signed measure on `(ℝ²)²` with density `p_1(y) p_1(z) a(y,z)`
(`paper-weak/sections/06-expansion.tex:72`). (Mathlib's `withDensityᵥ` is `0` for a density that
is not integrable; `KPZ.Weak.TwoPoints.Stmt` asserts that the density is integrable.) -/
def twoPointsLimit : SignedMeasure (Fin 2 → Plane) :=
  (volume : Measure (Fin 2 → Plane)).withDensityᵥ twoPointsDensity

/-- **Remark 6.7 of paper 1** (`r.twopoints`, `paper-weak/sections/06-expansion.tex:363-373`, with
the example "two positions" at `:70-77` and `(e.ex.a)` at `:72-75`), the limit of the coefficient
of order one of the law of two positions.

Printed: "The simplest law of positions is that of two positions drawn independently from `m_1`.
It has an expansion of every order (Proposition 6.6 below). Its coefficient of order zero is
`p_1 ⊗ p_1` [...]. The limit of its coefficient of order one has the density
`p_1(y) p_1(z) a(y,z)`, where `a` is given by (e.ex.a)."

Lean form. The coefficients of an expansion are unique (`06-expansion.tex:79-83`), so the claim is
stated for *every* expansion of order `k ≥ 1` of `E[m_1^{⊗2}]`: coefficients `A d l j` on the
torus (measures on the representatives) and limits `B j` on `(ℝ²)²`, with constant `C`, rate `θ`
and threshold `u⋆`, in the encoding of `KPZ.Weak.ProductsOfDensities.Stmt` at `s = 1`, `ℓ = 2`
(the observation of shape `densityShape 2` at time `T = 0`, whose sample is
`∫ f d m_1(H_0)^{⊗2}`; total variation is `weightedVariation 1`). The conclusion is that the
density `p_1(y) p_1(z) a(y,z)` is integrable on `(ℝ²)²` and that `B 1` is the signed measure with
this density. Proposition 6.6 (`KPZ.Weak.productsOfDensities`) provides such expansions, so the
conclusion is not vacuous. -/
def TwoPoints.Stmt : Prop :=
  Integrable twoPointsDensity ∧
  ∀ (η : Mollifier) (k : ℕ), 1 ≤ k → ∀ uStar θ C : ℝ, 0 < uStar → 0 < θ → 0 < C →
    ∀ (A : ℝ → ℝ≥0∞ → ℕ → SignedMeasure (Fin 2 → Plane)) (B : ℕ → SignedMeasure (Fin 2 → Plane)),
    (∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      (∀ j ≤ k, IsProjectedMeasure l (A d l j)) ∧
      ExpansionCoefficients (weightedVariation 1) k C θ d l.toReal
        (A d l) (fun j => (B j).map (projectPositions l))) →
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η uStar d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∃ ν : SignedMeasure (Fin 2 → Plane),
        IsObservation η d v μ P ξ 0 (densityShape 2) ν ∧
        ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) ν (A d l)) →
    B 1 = twoPointsLimit

end KPZ.Weak

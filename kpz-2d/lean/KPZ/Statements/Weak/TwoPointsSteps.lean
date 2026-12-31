module

public import KPZ.Statements.Weak.TwoPoints

/-!
# Paper 1, Remark 6.7: the two steps of the identification

Remark 6.7 (`KPZ.Weak.TwoPoints.Stmt`) identifies the limit of the coefficient of order one of
`E[m_1^{⊗2}]`. Its proof here goes in two steps, each stated below; the reduction of the remark
to them is `KPZ.Weak.twoPoints_of_steps`.

1. `TwoPoints.FixedCutoff.Stmt`: at fixed `ε = d` and `L = l`, the coefficient of order one is
   `lim_{v → 0} u⁻¹ (E[m_1^{⊗2}] - p_1^{⊗2})`, and this limit is the measure with density
   `p_1(y) p_1(z) a_{d,l}(y,z)` on the fundamental square, where `a_{d,l}` is `(e.ex.a)` with the
   kernels periodised and smoothed by the autocorrelation `ρ_d`. This is the first-order
   computation behind Remark 6.7 done on the stationary height instead of through the recursion:
   by Lemma 7.1 the centred height is `√v` times the stationary linear field plus `O(v)`, and a
   Taylor expansion of `m_1(y) m_1(z)` to second order in the height gives the covariance of the
   linear field, `∫_0^∞ (ρ_d * p_{2s})(x) ds` up to the constant mode, in the combination
   `c(y - z) - 2 (c * p_1)(y) - 2 (c * p_1)(z) + 3 (p_1 * c * p_1)(0)`; the shift `σ = s + 1`
   gives the four kernels of `(e.ex.a)`.
2. `TwoPoints.Limit.Stmt`: as `d → 0` and `l → ∞` these measures converge to the measure with
   density `p_1(y) p_1(z) a(y,z)`, against bounded continuous tests.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak

/-- The kernel `a_{d,l}` of `(e.ex.a)` on the torus `𝕋_l` with the smoothing `ρ_d`:
`a_{d,l}(y,z) = ∫_1^∞ ∫ ρ_d(w) (p^l_{2(σ-1)}(y-z-w) - 2 p^l_{2σ-1}(y-w) - 2 p^l_{2σ-1}(z-w)
+ 3 p^l_{2σ}(-w)) dw dσ`, where `p^l_t` is the periodised heat kernel and `ρ_d` the rescaled
autocorrelation of the mollifier. -/
def twoPointsTorusKernel (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (y z : Plane) : ℝ :=
  ∫ σ in Set.Ioi (1 : ℝ), ∫ w, rescale d η.autocorr w *
    (periodize l (heatKernel (2 * (σ - 1))) (y - z - w) -
      2 * periodize l (heatKernel (2 * σ - 1)) (y - w) -
      2 * periodize l (heatKernel (2 * σ - 1)) (z - w) +
      3 * periodize l (heatKernel (2 * σ)) (-w))

/-- The fundamental square of `𝕋_l²`, where measures of two positions on the torus live. -/
def twoPointsCell (l : ℝ≥0∞) : Set (Fin 2 → Plane) := Set.univ.pi fun _ => cell l

/-- The free law `p_1^{⊗2}` of two positions on `𝕋_l`, on the fundamental square. -/
def twoPointsTorusFree (l : ℝ≥0∞) : SignedMeasure (Fin 2 → Plane) :=
  ((volume : Measure (Fin 2 → Plane)).restrict (twoPointsCell l)).withDensityᵥ fun X =>
    periodize l (heatKernel 1) (X 0) * periodize l (heatKernel 1) (X 1)

/-- The coefficient of order one of `E[m_1^{⊗2}]` at cutoff `d` and side `l`, on the fundamental
square: the density `p^l_1(y) p^l_1(z) a_{d,l}(y,z)`. -/
def twoPointsTorusFirstOrder (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) :
    SignedMeasure (Fin 2 → Plane) :=
  ((volume : Measure (Fin 2 → Plane)).restrict (twoPointsCell l)).withDensityᵥ fun X =>
    periodize l (heatKernel 1) (X 0) * periodize l (heatKernel 1) (X 1) *
      twoPointsTorusKernel η d l (X 0) (X 1)

/-- **Step 1 of Remark 6.7: the coefficient of order one at fixed cutoff and side.** For
`0 < d ≤ 1 ≤ l < ∞`, every regular white noise, and stationary laws `μ v` for small `v > 0`, the
law `ν v` of two positions drawn from `m_1(H_0)` (the observation of shape `densityShape 2` at
`T = 0`) satisfies `u⁻¹ (ν v - p_1^{⊗2}) → twoPointsTorusFirstOrder η d l` in total variation as
`v → 0`, with `u = referenceCoupling η d v`. As in `KPZ.Weak.FirstOrder.Stmt` (Lemma 6.12 of
paper 1, `06-expansion.tex:528-530`), the limit is from `v > 0` at fixed `d, l`. Not a printed
statement: the computation behind `06-expansion.tex:70-77` and Remark 6.7 at fixed `ε, L`. -/
def TwoPoints.FixedCutoff.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d : ℝ, 0 < d → d ≤ 1 →
    ∀ (μ : ℝ → Measure Height) (ν : ℝ → SignedMeasure (Fin 2 → Plane)),
      (∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) →
      (∀ᶠ v in 𝓝[>] (0 : ℝ), IsObservation η d v (μ v) P ξ 0 (densityShape 2) (ν v)) →
      Tendsto (fun v => weightedVariation 1
          ((referenceCoupling η d v)⁻¹ • (ν v - twoPointsTorusFree l) -
            twoPointsTorusFirstOrder η d l))
        (𝓝[>] 0) (𝓝 0)

/-- **Step 2 of Remark 6.7: the limit `ε → 0`, `L → ∞`.** For every bounded continuous test
`f` of two positions, `∫ f d(twoPointsTorusFirstOrder η d l) → ∫ f d(twoPointsLimit)` as `d → 0`
and `l → ∞` jointly. Not a printed statement: the convergence of the coefficients of
`06-expansion.tex:70-77` to their limit, in the weak form that identifies the limit. -/
def TwoPoints.Limit.Stmt : Prop :=
  ∀ (η : Mollifier) (f : (Fin 2 → Plane) → ℝ), Continuous f → (∃ M, ∀ X, |f X| ≤ M) →
    Tendsto (fun p : ℝ × ℝ =>
        integrateSigned (twoPointsTorusFirstOrder η p.1 (ENNReal.ofReal p.2)) f)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (integrateSigned twoPointsLimit f))

end KPZ.Weak

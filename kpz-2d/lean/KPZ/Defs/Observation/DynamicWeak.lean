module

public import KPZ.Defs.MatrixMeasurements

/-!
# The dynamic measurements of paper 1 (KPZ-weak, Section 3.2)

`paper-weak/sections/03-results.tex:41-81` ("The coupling read from the dynamics"). As in the
paper, R is the unit of length: the cutoff is d = ε/R ≤ 1, the side of the torus l = L/R ≥ 1, and
τ ∈ (0, 1] is the short time of observation (`03-results.tex:43`).

* The tests (3.5) (`e.tests`, `03-results.tex:47-50`): f = −Δρ_{1/4},
  X_i(H) = ∫ ∂_i(ρ_d ∗ f) e^{H − F_1(H,0)}, Y(H) = ∫ f e^{H − F_1(H,0)}. The paper also writes them
  as integrals against the density m_1 = p_1 e^{H − F_1(H,0)}, "for instance Y = ∫ (f/p_1) m_1"
  (`03-results.tex:50`); the Lean form is this one, on the torus: the periodised numerator over the
  periodised heat kernel, integrated against m_1 (`KPZ.normalizedHeightTest`, as for the tests of
  the original paper). The paper-1 tests are the tests of the original paper for the bump ψ = η_{1/4}
  (`KPZ.Weak.slopeTest_eq`, `KPZ.Weak.curvatureTest_eq`).
* The expectations over the stationary height H are written, as in the original paper, with an initial height
  of law μ (a stationary law), an independent noise ξ under P, and the flow over the time τ.
* 𝒞 (`07-dynamics.tex:229-231`): 𝒞(t) = L⁻² Σ_k k₁² |k|² ρ̂_d(k)³ ρ̂_{1/4}(k)² e^{−|k|²t/2}, written
  with ρ̂_d(k) = η̂(dk)² and ρ̂_{1/4}(k) = η̂_{1/4}(k)² (`07-dynamics.tex:241`).
* 𝓡(N) (`03-results.tex:61-66`) is defined in the paper as a ratio of two expectations for the linear
  equation with diffusivity N; the Lean definition is its value 2(1 − 𝒞(Nτ)/𝒞(0)) from Lemma 7.3(i)
  (`07-dynamics.tex:258-262`), and Lemma 7.3(i) (`KPZ.Weak.LinearTest.Stmt`) proves that the ratio of
  the expectations has this value. Likewise "the numerator of 𝓡(1)" in (3.6) is (2v)(𝒞(0) − 𝒞(τ)).
* s(ε, L) (`03-results.tex:76-78`) is carried by the property `IsAsymmetryLimit` (the limit along
  every family of stationary laws), as the original paper does; its existence is Lemma 7.4.
* Ñ_R is carried by the property `IsDynamicRate`; its existence and uniqueness are in Theorem B.
* g̃ = Λ² Q̃ / Ñ³ (3.8), without the factor 2π of the original paper.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Laplacian Convolution Topology

namespace KPZ.Weak

/-- The curvature test function f = −Δρ_{1/4} of paper 1 (`03-results.tex:47`). -/
def curvatureFunction (η : Mollifier) : Plane → ℝ :=
  fun x => -Δ (rescale (1 / 4) η.autocorr) x

/-- The slope test function ∂_i(ρ_d ∗ f) of paper 1 ((3.5), `03-results.tex:48`); Lean coordinates
0, 1 are the paper's 1, 2. -/
def slopeFunction (η : Mollifier) (d : ℝ) (i : Fin 2) : Plane → ℝ :=
  fun x => gradient (rescale d η.autocorr ⋆ curvatureFunction η) x i

/-- The test X_i of paper 1 ((3.5), `03-results.tex:48`), as ∫ (∂_i(ρ_d ∗ f)/p_1) m_1 on the torus. -/
def slopeTest (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (i : Fin 2) : Height → ℝ :=
  normalizedHeightTest l (periodize l (slopeFunction η d i))

/-- The test Y of paper 1 ((3.5), `03-results.tex:48`), as ∫ (f/p_1) m_1 on the torus. -/
def curvatureTest (η : Mollifier) (l : ℝ≥0∞) : Height → ℝ :=
  normalizedHeightTest l (periodize l (curvatureFunction η))

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The mean square change E[(V(H_τ) − V(H_0))²] of a function V of the height over the time τ, for
an initial height of law μ. -/
def meanSquareChange (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (V : Height → ℝ) : ℝ :=
  ∫ h, ∫ ω, (V (flow η d v ξ 0 τ h ω) - V h) ^ 2 ∂P ∂μ

/-- The asymmetry 𝒜 = Σ_i E[X_i(H_0)² Y(H_τ) − X_i(H_τ)² Y(H_0)] of paper 1 ((3.7),
`03-results.tex:72`). -/
def asymmetry (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  ∑ i : Fin 2, ∫ h, ∫ ω,
    (slopeTest η d l i h ^ 2 * curvatureTest η l (flow η d v ξ 0 τ h ω) -
      slopeTest η d l i (flow η d v ξ 0 τ h ω) ^ 2 * curvatureTest η l h) ∂P ∂μ

/-- The covariance 𝒞(t) of the linear test of paper 1 (`07-dynamics.tex:229-231`), on the torus of
side l < ∞. -/
def linearCovariance (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (t : ℝ) : ℝ :=
  (l.toReal ^ 2)⁻¹ * ∑' m : Fin 2 → ℤ,
    (angularFrequency l m 0 ^ 2 * ‖angularFrequency l m‖ ^ 2 *
      cosineTransform η (d • angularFrequency l m) ^ 6 *
      cosineTransform (rescale (1 / 4) η) (angularFrequency l m) ^ 4 *
      Real.exp (-‖angularFrequency l m‖ ^ 2 * t / 2))

/-- The covariance 𝒞_{0,∞}(t) on the plane without cutoff (`07-dynamics.tex:236-238`). -/
def planeLinearCovariance (η : Mollifier) (t : ℝ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ k : Plane,
    k 0 ^ 2 * ‖k‖ ^ 2 * cosineTransform (rescale (1 / 4) η) k ^ 4 * Real.exp (-‖k‖ ^ 2 * t / 2)

/-- The ratio 𝓡(N) = 2(1 − 𝒞(Nτ)/𝒞(0)) of paper 1 (`03-results.tex:61-66`; value from Lemma 7.3(i),
`07-dynamics.tex:258-262`). -/
def rateFunction (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (τ N : ℝ) : ℝ :=
  2 * (1 - linearCovariance η d l (N * τ) / linearCovariance η d l 0)

/-- The effective noise Q̃_R of paper 1 ((3.6), `03-results.tex:67-69`):
v · E[(X_1(H_τ) − X_1(H_0))²] / (numerator of 𝓡(1)), with numerator (2v)(𝒞(0) − 𝒞(τ)). -/
def dynamicNoise (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  v * meanSquareChange η d v τ μ P ξ (slopeTest η d l 0) /
    (2 * v * (linearCovariance η d l 0 - linearCovariance η d l τ))

/-- N is a positive solution of 𝓡(N) = E[(X_1(H_τ) − X_1(H_0))²]/Var[X_1(H_0)], the effective
diffusivity Ñ_R of paper 1 ((3.6), `03-results.tex:67-69`). -/
def IsDynamicRate (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (N : ℝ) : Prop :=
  0 < N ∧ rateFunction η d l τ N =
    meanSquareChange η d v τ μ P ξ (slopeTest η d l 0) / variance (slopeTest η d l 0) μ

/-- s is the limit s(ε, L) = lim_{v → 0} 𝒜/v² of paper 1 (`03-results.tex:76-78`), along every
family μ(v) of stationary laws. -/
def IsAsymmetryLimit (η : Mollifier) (d τ : ℝ) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : Prop :=
  ∀ μ : ℝ → Measure Height,
    (∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) →
    Tendsto (fun v => asymmetry η d v τ (μ v) P ξ / v ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 s)

/-- The effective nonlinearity Λ_R = 𝒜/(s Q̃²) of paper 1 ((3.8), `03-results.tex:80`). -/
def dynamicNonlinearity (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : ℝ :=
  asymmetry η d v τ μ P ξ / (s * dynamicNoise η d v τ μ P ξ ^ 2)

/-- The second effective coupling g̃_R = Λ² Q̃ / Ñ³ of paper 1 ((3.8), `03-results.tex:80`). -/
def dynamicCoupling (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s N : ℝ) : ℝ :=
  dynamicNonlinearity η d v τ μ P ξ s ^ 2 * dynamicNoise η d v τ μ P ξ / N ^ 3

end KPZ.Weak

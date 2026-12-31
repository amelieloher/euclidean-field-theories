module

public import KPZ.Defs.Measurements
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The tests, ordered energy pairing, and directional measurements of Section 3. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Convolution Laplacian InnerProductSpace Topology

namespace KPZ

/-- The bump ψ in (3.4) (Section 3.1) is a mollifier supported in the smaller ball. -/
abbrev MatrixBump := {ψ : Mollifier // Function.support ψ.toFun ⊆ Metric.closedBall 0 (1 / 32)}

/-- The radial numerator f = -Δ(ψ ∗ ψ) of Ψ (Section 3.1). -/
def radialTestNumerator (ψ : MatrixBump) : Plane → ℝ :=
  fun x => -Δ ((ψ.val : Plane → ℝ) ⋆ (ψ.val : Plane → ℝ)) x

/-- The directional numerator ∂ᵢ(ρ_d ∗ f) of Φᵢ (Section 3.1). -/
def directionalTestNumerator (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    (i : Fin 2) : Plane → ℝ :=
  fun x => gradient (rescale d η.autocorr ⋆ radialTestNumerator ψ) x i

/-- The field test G_h from Section 7.1. Here h is already periodised, and the
denominator in the integral is the periodic heat kernel. The lifted maximiser gives the
same value as its torus projection when integrated against the periodic ratio. -/
def normalizedHeightTest (l : ℝ≥0∞) (h : Plane → ℝ) (H : Height) : ℝ :=
  ∫ x, h x / periodize l (heatKernel 1) x ∂maximiser 1 H 0

/-- Ψ of (3.4) (Section 3.1). -/
def radialHeightTest (ψ : MatrixBump) (l : ℝ≥0∞) : Height → ℝ :=
  normalizedHeightTest l (periodize l (radialTestNumerator ψ))

/-- Φᵢ of (3.4) (Section 3.1). Lean coordinates 0,1 correspond to 1,2. -/
def directionalHeightTest (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (l : ℝ≥0∞)
    (i : Fin 2) : Height → ℝ :=
  normalizedHeightTest l (periodize l (directionalTestNumerator η ψ d i))

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The energy pairing B(V,V') with order as in (3.5) (Section 3.1). -/
def energyPairing (η : Mollifier) (d v τ : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (V V' : Height → ℝ) : ℝ :=
  2 * ∫ t, ∫ h, ∫ ω, V' h * (V h - V (flow η d v ξ 0 t h ω)) ∂P
    ∂μ ∂scaledObservationTimeLaw τ

/-- The sum of the two skew entries in Definition 3.1. -/
def directionalSkew (η : Mollifier) (ψ : MatrixBump) (d v τ : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  ∑ i : Fin 2,
    let V := fun H => directionalHeightTest η ψ d l i H ^ 2
    let V' := radialHeightTest ψ l
    (energyPairing η d v τ μ P ξ V V' - energyPairing η d v τ μ P ξ V' V) / 2

/-- The real Fourier transform of an even integrable function, in the angular-frequency
convention of Section 7.2. -/
def cosineTransform (h : Plane → ℝ) (k : Plane) : ℝ :=
  ∫ x, h x * Real.cos ⟪k, x⟫_ℝ

/-- The angular frequency (2π/l)m of the integer mode m (Section 7.2). -/
def angularFrequency (l : ℝ≥0∞) (m : Fin 2 → ℤ) : Plane :=
  (2 * Real.pi / l.toReal) • WithLp.toLp 2 (fun i => (m i : ℝ))

/-- The Fourier integrand of C_{d,l} for the first directional test (Section 7.2).
At d = 0 the mollifier factor is one. -/
def directionalSpectrum (η : Mollifier) (ψ : MatrixBump) (d s : ℝ) (k : Plane) : ℝ :=
  k 0 ^ 2 * ‖k‖ ^ 2 * cosineTransform η (d • k) ^ 6 *
    cosineTransform ψ.val k ^ 4 * Real.exp (-‖k‖ ^ 2 * s / 2)

/-- C_{d,l}(s) of Section 7.2. The plane limit uses d = 0 and l = ∞.
The zero Fourier mode has weight zero and may be included in the sum. -/
def directionalCovariance (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (l : ℝ≥0∞) (s : ℝ) : ℝ :=
  if l = ⊤ then ((2 * Real.pi) ^ 2)⁻¹ * ∫ k, directionalSpectrum η ψ d s k
  else (l.toReal ^ 2)⁻¹ * ∑' m : Fin 2 → ℤ, directionalSpectrum η ψ d s (angularFrequency l m)

/-- The linear values in Definition 3.1 via the covariance formula of Lemma 7.3, at v = 1.
The common strength factor cancels from the definitions. -/
def linearDirectionalEnergy (η : Mollifier) (ψ : MatrixBump) (d τ : ℝ)
    (l : ℝ≥0∞) (N : ℝ) : ℝ :=
  (2 / N) * ∫ t, (directionalCovariance η ψ d l 0 - directionalCovariance η ψ d l (N * t))
    ∂scaledObservationTimeLaw τ

/-- The coefficient Q^dir of Definition 3.1. The factor v is cancelled
using the strength-one normalisation of the stationary linear diagonal entry. -/
def directionalNoise (η : Mollifier) (ψ : MatrixBump) (d v τ : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  let Φ₁ := directionalHeightTest η ψ d l 0
  energyPairing η d v τ μ P ξ Φ₁ Φ₁ / linearDirectionalEnergy η ψ d τ l 1

/-- The right-hand limit s_{d,l}(τ) in Definition 3.1.
The limit is required along every family μ(v) of stationary laws. Lemma 7.4 proves that it exists.
-/
def IsSkewNormalization (η : Mollifier) (ψ : MatrixBump) (d τ : ℝ) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : Prop :=
  ∀ μ : ℝ → Measure Height,
    (∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) →
    Tendsto (fun v => directionalSkew η ψ d v τ (μ v) P ξ / v ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 s)

/-- The effective nonlinearity Λ_R of Definition 3.1. -/
def directionalNonlinearity (η : Mollifier) (ψ : MatrixBump) (d v τ : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : ℝ :=
  directionalSkew η ψ d v τ μ P ξ /
    (s * directionalNoise η ψ d v τ μ P ξ ^ 2)

/-- The characterisation of the relaxation rate N in Definition 3.1.
The rate is carried by this relation and its existence and uniqueness in Proposition 7.5. -/
def IsDirectionalRate (η : Mollifier) (ψ : MatrixBump) (d v τ : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (N : ℝ) : Prop :=
  let Φ₁ := directionalHeightTest η ψ d l 0
  0 < N ∧
    energyPairing η d v τ μ P ξ Φ₁ Φ₁ / variance Φ₁ μ =
      linearDirectionalEnergy η ψ d τ l N / (directionalCovariance η ψ d l 0 / N)

/-- The directional coupling of Definition 3.1, evaluated at the positive
rate N characterised by `IsDirectionalRate`. -/
def directionalCoupling (η : Mollifier) (ψ : MatrixBump) (d v τ : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s N : ℝ) : ℝ :=
  directionalNonlinearity η ψ d v τ μ P ξ s ^ 2 * directionalNoise η ψ d v τ μ P ξ /
    (2 * Real.pi * N ^ 3)

end KPZ

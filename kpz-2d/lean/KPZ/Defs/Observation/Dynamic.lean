module

public import KPZ.Defs.MatrixMeasurements

/-!
# The dynamic measurements at a general law of observation times

The measurements of Section 3.1 of the original paper
(`paper/sections/03-results.tex:37-58`, Definition 3.1). Draft 4 averages the two-time
expectations over the law β_τ of `τ · min(1, Exp(1))` (`KPZ.scaledObservationTimeLaw τ`).
Paper 1 (`paper-weak/sections/03-results.tex:41-81`, Section 3.2) observes at the single
time τ. Here the energy pairing, the skew entry, the linear energy, the noise, the skew
normalisation, the nonlinearity, the rate and the coupling of `KPZ.Defs.MatrixMeasurements` are
defined for an arbitrary law ν of observation times. The objects of the original paper are the instance
ν = β_τ by `rfl` (`KPZ.Observation.energyPairing_scaled` and its companions in
`KPZ.Proofs.Observation.Dynamic.Instances`), and the paper-1 objects the instance ν = δ_τ
(`KPZ.Defs.Observation.DynamicWeak`).

The coupling keeps the normalisation Λ²Q/(2πN³) of the original paper; paper 1 drops the factor 2π
(`KPZ.Weak.dynamicCoupling`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Observation

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The energy pairing B_ν(V, V') = 2 ∫ E[V'(H_0)(V(H_0) − V(H_t))] ν(dt) (original paper, (3.5), with
β_τ replaced by ν). -/
def energyPairing (ν : Measure ℝ) (η : Mollifier) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (V V' : Height → ℝ) : ℝ :=
  2 * ∫ t, ∫ h, ∫ ω, V' h * (V h - V (flow η d v ξ 0 t h ω)) ∂P ∂μ ∂ν

/-- The sum of the two skew entries of Definition 3.1 of the original paper at the law ν. -/
def directionalSkew (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  ∑ i : Fin 2,
    let V := fun H => directionalHeightTest η ψ d l i H ^ 2
    let V' := radialHeightTest ψ l
    (energyPairing ν η d v μ P ξ V V' - energyPairing ν η d v μ P ξ V' V) / 2

/-- The linear energy (2/N) ∫ (C(0) − C(N t)) ν(dt) at strength one (original paper, Lemma 7.3,
with β_τ replaced by ν). For ν = δ_τ it is (2/N)(C(0) − C(Nτ)), the numerator of 𝓡(N) of
paper 1 at v = 1 (`paper-weak/sections/07-dynamics.tex:258-262`). -/
def linearDirectionalEnergy (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    (l : ℝ≥0∞) (N : ℝ) : ℝ :=
  (2 / N) * ∫ t, (directionalCovariance η ψ d l 0 - directionalCovariance η ψ d l (N * t)) ∂ν

/-- The noise coefficient Q^dir of Definition 3.1 of the original paper at the law ν. -/
def directionalNoise (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  let Φ₁ := directionalHeightTest η ψ d l 0
  energyPairing ν η d v μ P ξ Φ₁ Φ₁ / linearDirectionalEnergy ν η ψ d l 1

/-- s is the right-hand limit of the skew entry divided by v², along every family μ(v) of
stationary laws (original paper, Definition 3.1, with β_τ replaced by ν). -/
def IsSkewNormalization (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : Prop :=
  ∀ μ : ℝ → Measure Height,
    (∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) →
    Tendsto (fun v => directionalSkew ν η ψ d v (μ v) P ξ / v ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 s)

/-- The effective nonlinearity of Definition 3.1 of the original paper at the law ν. -/
def directionalNonlinearity (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : ℝ :=
  directionalSkew ν η ψ d v μ P ξ / (s * directionalNoise ν η ψ d v μ P ξ ^ 2)

/-- The characterisation of the rate N of Definition 3.1 of the original paper at the law ν. -/
def IsDirectionalRate (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (N : ℝ) : Prop :=
  let Φ₁ := directionalHeightTest η ψ d l 0
  0 < N ∧
    energyPairing ν η d v μ P ξ Φ₁ Φ₁ / variance Φ₁ μ =
      linearDirectionalEnergy ν η ψ d l N / (directionalCovariance η ψ d l 0 / N)

/-- The directional coupling of Definition 3.1 of the original paper at the law ν, Λ²Q/(2πN³). -/
def directionalCoupling (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s N : ℝ) : ℝ :=
  directionalNonlinearity ν η ψ d v μ P ξ s ^ 2 * directionalNoise ν η ψ d v μ P ξ /
    (2 * Real.pi * N ^ 3)

end KPZ.Observation

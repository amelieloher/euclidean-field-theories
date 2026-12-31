module

public import KPZ.Statements.Sec10.Stationary

/-! Two facts that several proofs of Sections 8 and 10 use. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- The representation (10.9), Section 10.3, used for Proposition 10.4 and Lemma 10.6.
After the removal of the noise on `[0,2]` the smoothed height at time `t ≥ 2` is the logarithm of an
integral of the smoothed starting height against the two-ended mass on `[1,t+1]`, up to the
logarithm `R` of the removal ratio, which has a second moment of `exp R` and all moments of
`exp (-R)` bounded uniformly. The paper subtracts `F₁(H₀,0) + γ̄t` on both sides; here both stay in
place. -/
def StationaryRepresentation.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ H₀ : Ωl → Height, Measurable H₀ → Pl.map H₀ = μ →
  Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξl (Set.Ici 0 ×ˢ Set.univ)) Pl →
  ∀ t : ℝ, 2 ≤ t → ∀ y : Plane, ∃ R : Ωl → ℝ, AEMeasurable R Pl ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * R ω) + Real.exp (-p * R ω)) ∂Pl) ≤ ENNReal.ofReal C ∧
    ∀ᵐ ω ∂Pl,
      let f := fun x : Plane => heatKernel t (y - x) *
        Real.exp (smoothedHeight 1 (H₀ ω) x + twoEndedHeight η d v ξl 1 (t + 1) x y ω)
      Integrable f ∧
        smoothedHeight 1 (flow η d v ξl 0 t (H₀ ω) ω) y = Real.log (∫ x, f x) + R ω

/-- The sampled law depends on the kernel of the end points only up to null sets of the noise. The
statements about sampled paths from a random start (Lemma 8.11, Proposition 10.5) give one such
kernel; by this fact they hold for every kernel with the same fibres. -/
def SampledLawCongrKernel.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (ν ν' : Kernel Ω (Plane × Plane)),
    IsMarkovKernel ν → IsMarkovKernel ν' → (∀ᵐ ω ∂P, ν ω = ν' ω) →
      sampledLaw η d v P ξ I s t ν = sampledLaw η d v P ξ I s t ν'

end KPZ.Foundations

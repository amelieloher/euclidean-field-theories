module

public import KPZ.Defs.HelfferSjostrand
public import KPZ.Defs.Measurements

/-!
# The three measurements read from the energy of the derivative

Section 2.1: by (2.5) the variance and the noise are averages of the energies `|n_{t-s}(H_s)|²_w`.
Section 6.1: by Corollary 5.3 the spread is an integral of differences of the energies of the
maximisers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **The variance and the noise are averages of energies** (Section 2.1). For
`Φ = F_1(·, 0)` and for `Φ = ⟨F_1(H, ·)⟩`, with `n_t` the derivative of `E[Φ(H_t) | H_0]`, the
conditional variance in (2.8) and (2.9) is `E[∫_0^t |n_{t-s}(H_s)|²_w ds | H_0]`, at every periodic
initial height and every `t > 0`. Hence the two measurements are the averages of these energies over
the stationary law and the observation time.

The conclusion includes that every term has its meaning: `Φ(H_t)` is square integrable, the
conditional expectations are differentiable on `C(𝕋_l)`, and the energies and the conditional
variances are integrable. -/
def VarianceNoiseEqEnergy.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 0 < v → 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    let Φ₁ : Height → ℝ := fun h => smoothedHeight 1 h 0
    let Φ₂ : Height → ℝ := fun h => cellMean l (smoothedHeight 1 h)
    let energy := fun (Φ : Height → ℝ) (t : ℝ) (h : Height) => ∫ s in (0 : ℝ)..t, ∫ ω,
      dualEnergy η d v l (fieldDeriv η d v P ξ (t - s) Φ (flow η d v ξ 0 s h ω)) ∂P
    (∀ Φ : Height → ℝ, Φ = Φ₁ ∨ Φ = Φ₂ →
      (∀ h : Height, IsPeriodic l h → ∀ t : ℝ, 0 < t →
        MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
        (∀ r ∈ Set.Icc 0 t,
          Differentiable ℝ (onTorus l fun g => ∫ ω, Φ (flow η d v ξ 0 r g ω) ∂P)) ∧
        Integrable (fun q : ℝ × Ω =>
            dualEnergy η d v l (fieldDeriv η d v P ξ (t - q.1) Φ (flow η d v ξ 0 q.1 h q.2)))
          ((volume.restrict (Set.Icc 0 t)).prod P) ∧
        condVariance η d v P ξ t Φ h = energy Φ t h) ∧
      Integrable (fun p : ℝ × Height => condVariance η d v P ξ p.1 Φ p.2)
        (observationTimeLaw.prod μ) ∧
      Integrable (fun p : ℝ × Height => energy Φ p.1 p.2) (observationTimeLaw.prod μ)) ∧
    pointVariance η d v μ P ξ =
      (pointVarianceNormalization η d l)⁻¹ * ∫ t, ∫ h, energy Φ₁ t h ∂μ ∂observationTimeLaw ∧
    measuredNoise η d v μ P ξ =
      l.toReal ^ 2 / meanObservationTime * ∫ t, ∫ h, energy Φ₂ t h ∂μ ∂observationTimeLaw

/-- **The limit of the maximiser** (Section 6.1). For every periodic `h`, "`m_s` converges in total
variation to `m_∞ = e^H / ∫_{𝕋_l} e^H`" as `s → ∞`. The measures are compared on `𝕋_l`: the density
of `m_s^x(h)` on `𝕋_l` is `p_s^l(x - y) e^{h(y) - F_s(h, x)}`. The centre `x` is arbitrary. -/
def MaximiserLimit.Stmt : Prop :=
  ∀ l : ℝ≥0∞, 0 < l → l < ⊤ → ∀ h : Height, IsPeriodic l h → ∀ x : Plane,
    Filter.Tendsto (fun s : ℝ => ∫ y in cell l,
      |periodize l (heatKernel s) (x - y) * Real.exp (h y - smoothedHeight s h x) -
        Real.exp (h y) / ∫ z in cell l, Real.exp (h z)|) Filter.atTop (nhds 0)

/-- **The spread read from the energy of the maximiser** (Section 6.1). With
`m_∞ = e^H / ∫_{𝕋_l} e^H`, for every `s > 0`
`E[|∇F_s(H, 0)|²] = E[|m_s|²_w] - E[|m_∞|²_w]`,
and the spread is `1 + (2 log 2)⁻¹ ∫_1^2 E[|m_s|²_w - |m_∞|²_w] ds`. The integrabilities are part of
the conclusion. -/
def SpreadEqEnergyDifference.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 0 < v → 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    let E := fun (s : ℝ) (h : Height) => pairing η d v l (maximiser s h 0) (maximiser s h 0)
    let E₀ := fun h : Height => pairing η d v l (gibbs l h) (gibbs l h)
    Integrable E₀ μ ∧
    (∀ s : ℝ, 0 < s → Integrable (E s) μ ∧
      Integrable (fun h : Height => ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2) μ ∧
      ∫ h : Height, ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2 ∂μ = (∫ h, E s h ∂μ) - ∫ h, E₀ h ∂μ) ∧
    IntervalIntegrable (fun s => ∫ h, (E s h - E₀ h) ∂μ) volume 1 2 ∧
    spread μ = 1 + (2 * Real.log 2)⁻¹ * ∫ s in (1 : ℝ)..2, ∫ h, (E s h - E₀ h) ∂μ

end KPZ

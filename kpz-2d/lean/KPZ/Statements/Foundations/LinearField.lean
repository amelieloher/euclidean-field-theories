module

public import KPZ.Defs.StationaryLinear
public import KPZ.Defs.MatrixMeasurements
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Analysis.Complex.Trigonometric

/-! The centred stationary heat field and the past Duhamel estimate of Section 7. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

/-- The same-noise stationary convolution used in Lemma 7.1, Section 7.2 and the proof of
Lemma 7.3.
The last identity gives the finite-time increment of the heat convolution with the same
white-noise test as the centred mild equation. Pointwise noise evaluation is identified
almost surely at each `(t,x)`. Bounds are uniform in time and the noise space at fixed
positive rate, cutoff and period. -/
def StationaryHeatConvolution.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 1 ≤ l → l < ⊤ →
    ∀ N : ℝ, 0 < N → ∀ (j : ℕ) (p : ℝ), 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      let L := stationaryHeatHeight η d N ξ
      Measurable (Function.uncurry L) ∧
      (∀ t, (∀ᵐ ω ∂P, IsPeriodic l (L t ω) ∧ cellMean l (L t ω) = 0 ∧
          ContDiff ℝ (⊤ : ℕ∞) (L t ω : Plane → ℝ)) ∧
        AEMeasurable (fun ω => spatialCnNorm j (L t ω)) P ∧
        eLpNorm (fun ω => spatialCnNorm j (L t ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C) ∧
      ∀ t x, ∃ hf : MemLp (stationaryHeatProfile η d l N t x) 2 (spaceTimeMeasure l),
        (fun ω => L t ω x) =ᵐ[P] ξ (hf.toLp _) ∧
        ∀ r < t,
          (fun ω => L t ω x - heatFlow (N * (t-r)) (L r ω) x) =ᵐ[P]
            ξ (restrictTest (Set.Icc r t ×ˢ Set.univ) (hf.toLp _))

/-- The complex torus modes and their bilinear covariance (7.2), Section 7.2.
The two real components form one real Gaussian process, including at unequal times.
The conjugacy relation uses the opposite integer frequency. The rate-N formula and
weighted summability in each finite Lᵖ give the interchanges of sums and integrals. -/
def StationaryHeatFourierModes.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ N : ℝ, 0 < N →
    let L := stationaryHeatHeight η d N ξ
    let k := angularFrequency l
    let X := fun (m : Fin 2 → ℤ) (t : ℝ) (ω : Ω) =>
      (((l.toReal ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x in cell l,
        (L t ω x : ℂ) * Complex.exp (-(⟪k m, x⟫_ℝ : ℂ) * Complex.I)
    IsGaussianProcess (fun (b : (Fin 2 → ℤ) × ℝ × Bool) ω =>
      if b.2.2 then (X b.1 b.2.1 ω).re else (X b.1 b.2.1 ω).im) P ∧
    (∀ m t, (∫ ω, X m t ω ∂P) = 0 ∧
      (fun ω => X (-m) t ω) =ᵐ[P] fun ω => star (X m t ω)) ∧
    (∀ t, (X 0 t) =ᵐ[P] 0) ∧
    (∀ m n t r, Integrable (fun ω => X m t ω * X n r ω) P ∧
      (∫ ω, X m t ω * X n r ω ∂P) =
        if m ≠ 0 ∧ n = -m then
          ((cosineTransform η (d • k m) ^ 2 / (N * l.toReal ^ 2 * ‖k m‖ ^ 2) *
            Real.exp (-N * ‖k m‖ ^ 2 * |t-r| / 2) : ℝ) : ℂ)
        else 0) ∧
    (∀ (p : ℝ), 1 ≤ p → ∀ (j : ℕ),
      (∀ t m, MemLp (X m t) (ENNReal.ofReal p) P) ∧
      (∑' m, ENNReal.ofReal ((1 + ‖k m‖) ^ j) *
        eLpNorm (X m 0) (ENNReal.ofReal p) P) < ⊤ ∧
      ∀ m t, eLpNorm (X m t) (ENNReal.ofReal p) P =
        eLpNorm (X m 0) (ENNReal.ofReal p) P) ∧
    ∀ t r, P.map (fun ω => (L t ω, L r ω)) = P.map (fun ω => (L r ω, L t ω))

/-- The finite-period heat gap and the mixed-norm Duhamel bound (7.1) at
Step 2 of the proof of Lemma 7.1. Each factor has a uniform-in-time L^(2p)(C^(j+1)) bound.
The past integrals are absolutely convergent at each spatial point almost surely.
The field is jointly measurable in the noise and the point, as its pairings in Section 7 need. -/
def CenteredHeatDuhamelMemLp.Stmt : Prop :=
  ∀ (l : ℝ≥0∞), 1 ≤ l → l < ⊤ → ∀ (j : ℕ) (p : ℝ), 1 ≤ p →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ h : Height, IsPeriodic l h → cellMean l h = 0 → ContDiff ℝ (j : ℕ) (h : Plane → ℝ) →
      ∀ s : ℝ, 0 ≤ s →
        spatialCnNorm j (heatFlow s h) ≤ ENNReal.ofReal (C * Real.exp (-c * s)) *
          spatialCnNorm j h) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a b : ℝ → Ω → Height), Measurable (Function.uncurry a) → Measurable (Function.uncurry b) →
      (∀ s, ∀ᵐ ω ∂P, IsPeriodic l (a s ω) ∧ IsPeriodic l (b s ω) ∧
        ContDiff ℝ (j+1 : ℕ) (a s ω : Plane → ℝ) ∧
        ContDiff ℝ (j+1 : ℕ) (b s ω : Plane → ℝ)) →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ s, eLpNorm (fun ω => spatialCnNorm (j+1) (a s ω)) (ENNReal.ofReal (2*p)) P ≤
        ENNReal.ofReal A) →
      (∀ s, eLpNorm (fun ω => spatialCnNorm (j+1) (b s ω)) (ENNReal.ofReal (2*p)) P ≤
        ENNReal.ofReal B) →
      ∀ t : ℝ,
        let Q := fun ω => centeredHeatDuhamel l (fun s => a s ω) (fun s => b s ω) t
        (∀ x, ∀ᵐ ω ∂P, IntegrableOn (fun s =>
          let g := fun y => ⟪gradient (a s ω) y, gradient (b s ω) y⟫_ℝ
          heatFlow (t-s) g x - cellMean l g) (Set.Iio t)) ∧
        StronglyMeasurable (fun z : Ω × Plane => Q z.1 z.2) ∧
        (∀ᵐ ω ∂P, ContDiff ℝ (j : ℕ) (Q ω) ∧ IsPeriodic l (Q ω) ∧ cellMean l (Q ω) = 0) ∧
        AEMeasurable (fun ω => spatialCnNorm j (Q ω)) P ∧
        eLpNorm (fun ω => spatialCnNorm j (Q ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C*A*B)

end KPZ.Foundations

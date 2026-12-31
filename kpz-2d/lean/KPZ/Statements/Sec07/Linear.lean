module

public import KPZ.Defs.StationaryLinear
public import KPZ.Defs.MatrixMeasurements

/-! The small-strength expansion of the stationary field and its tests. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 7.1, The stationary field at small strength.
The centred height is √v times the stationary linear convolution plus v times its
centred quadratic Duhamel field, with O(v^(3/2)) error in L^p(C^j). Constants at fixed
d and l may depend on both, as in the paper. All three terms are evaluated on the
same space with the same noise. Operator norms replace coordinate derivative maxima.
Extended moments, a.e. smoothness and the integrability of the past convolution
make the norms and Duhamel integrals meaningful. The quadratic field is jointly measurable in the
noise and the point, which its pairings in Corollary 7.2 need. The bilinear estimate used in
Step 2 of the proof of Lemma 7.1 is `Foundations.CenteredHeatDuhamelMemLp`. -/
def StationaryFieldExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 1 ≤ l → l < ⊤ →
    ∀ (j : ℕ) (p : ℝ), 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
      ∀ t : ℝ,
        let L := fun s ω => stationaryHeatHeight η d 1 ξ s ω
        let Q := fun ω => centeredHeatDuhamel l (fun s => L s ω) (fun s => L s ω) t
        let V := fun ω => center l (H t ω)
        let E := fun ω x => V ω x - Real.sqrt v * L t ω x - v * Q ω x
        (∀ x, ∃ hf : MemLp (stationaryHeatProfile η d l 1 t x) 2 (spaceTimeMeasure l),
          (fun ω => L t ω x) =ᵐ[P] ξ (hf.toLp _)) ∧
        (∀ x, ∀ᵐ ω ∂P, IntegrableOn (fun s =>
          let g := fun y => ‖gradient (L s ω) y‖ ^ 2
          heatFlow (t-s) g x - cellMean l g) (Set.Iio t)) ∧
        (∀ᵐ ω ∂P, ContDiff ℝ (↑(⊤ : ℕ∞)) (L t ω : Plane → ℝ) ∧
          ContDiff ℝ (↑(⊤ : ℕ∞)) (Q ω) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) (V ω : Plane → ℝ)) ∧
        StronglyMeasurable (fun z : Ω × Plane => Q z.1 z.2) ∧
        AEMeasurable (fun ω => spatialCnNorm j (L t ω)) P ∧
        AEMeasurable (fun ω => spatialCnNorm j (Q ω)) P ∧
        AEMeasurable (fun ω => spatialCnNorm j (E ω)) P ∧
        (∫⁻ ω, (spatialCnNorm j (L t ω)) ^ p ∂P) ^ (1 / p) +
          (∫⁻ ω, (spatialCnNorm j (Q ω)) ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal C ∧
        (∫⁻ ω, (spatialCnNorm j (E ω)) ^ p ∂P) ^ (1 / p) ≤
          ENNReal.ofReal (C * v ^ (3 / 2 : ℝ))

/-- Corollary 7.2, The tests at small strength.
For a smooth periodic zero-mean h, the test G_h has the stated linear and quadratic
terms plus an L^p error of order v^(3/2). The L^p assertion includes strong measurability.
The integral over the fundamental cell implements the torus integral in each term. -/
def NormalizedHeightTestExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 1 ≤ l → l < ⊤ →
    ∀ h : Plane → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) h → IsPeriodic l h → cellMean l h = 0 →
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
      ∀ t : ℝ,
        let L := fun s ω => stationaryHeatHeight η d 1 ξ s ω
        let Q := fun ω => centeredHeatDuhamel l (fun s => L s ω) (fun s => L s ω) t
        let lin := fun ω => ∫ x in cell l, h x * L t ω x
        let quad := fun ω =>
          (∫ x in cell l, h x * Q ω x) + (1/2 : ℝ) * (∫ x in cell l, h x * L t ω x ^ 2) -
            lin ω * (∫ x in cell l, periodize l (heatKernel 1) x * L t ω x)
        let E := fun ω => normalizedHeightTest l h (H t ω) - Real.sqrt v * lin ω - v * quad ω
        MemLp E (ENNReal.ofReal p) P ∧ eLpNorm E (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * v ^ (3 / 2 : ℝ))

end KPZ

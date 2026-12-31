module

public import KPZ.Proofs.Sec07.Skew.TestPairing
import KPZ.Proofs.Sec07.Skew.StationaryPairing
import KPZ.Proofs.Sec07.Covariance.TestTransform
import KPZ.Proofs.Sec07.Entries.Numerator

/-! Regularity of the periodized tests and the skew difference in their
stationary two-time expectations. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Skew

open Covariance (angularTransform)

public theorem radial_test_data (ψ : MatrixBump) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    let h := periodize l (radialTestNumerator ψ)
    ContDiff ℝ (⊤ : ℕ∞) h ∧ IsPeriodic l h ∧ cellMean l h = 0 := by
  apply test_periodized_data hl hlt (KPZ.Covariance.radial_regular ψ).1 ?_ ?_
  · exact (KPZ.Covariance.radial_support ψ).trans (Metric.closedBall_subset_closedBall (by
    norm_num))
  · simp only [KPZ.Covariance.radial_transform, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true,
      zero_pow, Complex.ofReal_zero, zero_mul]

public theorem directional_test_data (η : Mollifier) (ψ : MatrixBump) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (i : Fin 2) :
    let h := periodize l (directionalTestNumerator η ψ d i)
    ContDiff ℝ (⊤ : ℕ∞) h ∧ IsPeriodic l h ∧ cellMean l h = 0 := by
  apply test_periodized_data hl hlt (KPZ.MatrixEntryProof.test_regular η ψ hd.1 i).1
    (KPZ.MatrixEntryProof.test_support η ψ hd.1 hd.2 i) ?_
  simp only [Skew.test_transform η ψ hd.1 i, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, mul_zero, zero_mul]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

private theorem skew_single_readout (η : Mollifier) (ψ : MatrixBump) {d v τ : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {H : ℝ → Ω → Height} (hH : IsStationarySolution η d v ξ P H) (hτ : 0 ≤ τ) (i : Fin 2) :
    let V := fun z => directionalHeightTest η ψ d l i z ^ 2
    let W := radialHeightTest ψ l
    let S := fun t => ∫ ω, V (H 0 ω) * W (H t ω) - V (H t ω) * W (H 0 ω) ∂P
    Integrable S (scaledObservationTimeLaw τ) ∧
      (energyPairing η d v τ μ P ξ V W - energyPairing η d v τ μ P ξ W V) / 2 =
        ∫ t, S t ∂scaledObservationTimeLaw τ := by
  let f := periodize l (radialTestNumerator ψ)
  let g := periodize l (directionalTestNumerator η ψ d i)
  let V := fun z => directionalHeightTest η ψ d l i z ^ 2
  let W := radialHeightTest ψ l
  let V' := fun z => testQuotient l g z ^ 2
  let W' := testQuotient l f
  have hl₀ := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd.2).trans hl
  obtain ⟨hf, hfp, _⟩ := radial_test_data ψ hl hlt
  obtain ⟨hg, hgp, _⟩ := directional_test_data η ψ hd hl hlt i
  obtain ⟨A, hA, ha⟩ := testQuotient_bound hl₀ hlt hf.continuous hfp
  obtain ⟨B, hB, hb⟩ := testQuotient_bound hl₀ hlt hg.continuous hgp
  have hVm : Measurable V' := (testQuotient_measurable hl₀ hlt hg.continuous).pow_const 2
  have hWm : Measurable W' := testQuotient_measurable hl₀ hlt hf.continuous
  have he (z : Height) (hz : IsPeriodic l z) : V' z = V z ∧ W' z = W z :=
    ⟨congrArg (fun y : ℝ => y^2) (testQuotient_eq hl₀ hlt hg.continuous hgp hz),
      testQuotient_eq hl₀ hlt hf.continuous hfp hz⟩
  have hbound (z : Height) : |V' z| ≤ max A (B^2) ∧ |W' z| ≤ max A (B^2) := by
    refine ⟨?_, (ha z).trans (le_max_left _ _)⟩
    change |testQuotient l g z ^ 2| ≤ _
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb z) 2).trans (le_max_right _ _)
  exact energy_skew_stationary hd.1 hv hdl hlt hξ hμ hH hτ hVm hWm he
    (hA.trans (le_max_left A (B^2))) hbound

public theorem skew_readout (η : Mollifier) (ψ : MatrixBump) {d v τ : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {H : ℝ → Ω → Height} (hH : IsStationarySolution η d v ξ P H) (hτ : 0 ≤ τ) :
    let V := fun i z => directionalHeightTest η ψ d l i z ^ 2
    let W := radialHeightTest ψ l
    let S := fun t => ∑ i : Fin 2,
      ∫ ω, V i (H 0 ω) * W (H t ω) - V i (H t ω) * W (H 0 ω) ∂P
    Integrable S (scaledObservationTimeLaw τ) ∧
      directionalSkew η ψ d v τ μ P ξ = ∫ t, S t ∂scaledObservationTimeLaw τ := by
  let V := fun i z => directionalHeightTest η ψ d l i z ^ 2
  let W := radialHeightTest ψ l
  let S := fun (i : Fin 2) (t : ℝ) =>
    ∫ ω, V i (H 0 ω) * W (H t ω) - V i (H t ω) * W (H 0 ω) ∂P
  have h (i : Fin 2) := skew_single_readout η ψ hd hv hl hlt hξ hμ hH hτ i
  have hS (i : Fin 2) : Integrable (S i) (scaledObservationTimeLaw τ) := (h i).1
  refine ⟨integrable_finsetSum _ (fun i _ => hS i), ?_⟩
  dsimp only [directionalSkew]
  rw [integral_finsetSum _ (fun i _ => hS i)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

end KPZ.Skew

module

public import Phi44.Proofs.P1.OU.SampledCellMoment
import Phi44.Proofs.P1.OU.CellTestIntegrability
import Phi44.Proofs.P1.OU.HeatObservableErrors

/-!
# Characteristic comparison of sampled and cell tests

The mean cell discrepancy vanishes under the scaling limit for every
finite collection of observation times and Schwartz tests.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal ENNReal

namespace Phi44.Proofs

/-- Finite sums of sampled and cell tests have asymptotically equal
characteristic functions at nonnegative observation times. -/
public theorem ou_sampled_cell_char_error (hCrit : CriticalPoint.Stmt)
    (hRev : CriticalLangevinStationaryReversible.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Ioo 0 g₀, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
      IsCriticalLangevin g ξ φ P → ∀ (K : ℕ) (t : ℕ → ℝ≥0) (f : ℕ → SchwartzTestFn),
      let A := fun R w => ∑ k ∈ range K, rescaledTested φ R (f k) (t (k + 1)) w
      let S := fun R w => ∑ k ∈ range K, ∑' x : Site, ouSampleWeight (f k) R x * φ (R ^ 2 * t (k + 1)) w x
      Tendsto (fun R : ℝ => (∫ w, Complex.exp ((A R w : ℂ) * Complex.I) ∂P) -
        ∫ w, Complex.exp ((S R w : ℂ) * Complex.I) ∂P) atTop (𝓝 0) := by
  obtain ⟨d, hd, he⟩ := ou_sampled_cell_error_le hCrit
  obtain ⟨e, he', hSpin⟩ := ou_critical_spin_second_moment hCrit
  obtain ⟨r, hr, hR⟩ := hRev
  refine ⟨min d (min e r), lt_min hd (lt_min he' hr), ?_⟩
  intro g hg Ω _ P _ ξ φ hφ K t f A S
  have hg₁ : g ∈ Ioo 0 d := ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  have hg₂ : g ∈ Ioo 0 e := ⟨hg.1, (hg.2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)⟩
  have hg₃ : g ∈ Ioo 0 r := ⟨hg.1, (hg.2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)⟩
  have hstat := ((hR g hg₃).2 Ω P ξ φ hφ).1
  choose C hC hErr using fun k => he (f k)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have htend : Tendsto (fun R : ℝ => (∑ k ∈ range K, C k) * R⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (∑ k ∈ range K, C k)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR₁
  let s := fun k => R ^ 2 * (t (k + 1) : ℝ)
  let X := fun k w => rescaledTested φ R (f k) (t (k + 1)) w
  let Y := fun k w => ∑' x : Site, ouSampleWeight (f k) R x * φ (s k) w x
  have hLaw (k : ℕ) := ou_stationary_critical_hasLaw hstat hφ.initial_law (show 0 ≤ s k by dsimp [s]; positivity)
  have hOne (k : ℕ) (x : Site) :
      Integrable (fun w => φ (s k) w x) P ∧
        (∫ w, |φ (s k) w x| ∂P) ≤ (ENNReal.ofReal (latticeGreen 0) ^ ((2 : ℝ)⁻¹)).toReal := by
    apply ou_first_moment_of_second
      (((measurable_pi_apply x).comp_aemeasurable (hLaw k).aemeasurable).aestronglyMeasurable)
      ENNReal.ofReal_lt_top
    change (∫⁻ w, ‖φ (s k) w x‖ₑ ^ 2 ∂P) ≤ _
    rw [(hLaw k).lintegral_comp (f := fun z => ‖z x‖ₑ ^ 2) ((measurable_pi_apply x).enorm.pow_const 2).aemeasurable]
    exact hSpin g hg₂ x
  have hX (k : ℕ) : AEStronglyMeasurable (X k) P :=
    ou_cell_test_aestronglyMeasurable (hLaw k).aemeasurable R (f k)
      (ou_cell_test_integrable_ae (hLaw k).aemeasurable R (f k) (f k).integrable (hOne k))
  have hY (k : ℕ) : AEStronglyMeasurable (Y k) P :=
    AEStronglyMeasurable.tsum fun x => ((measurable_pi_apply x).comp_aemeasurable
      (hLaw k).aemeasurable).aestronglyMeasurable.const_mul _
  have hBound (k : ℕ) := hErr k g hg₁ (hLaw k) R hR₁
  have hh := ou_characteristic_sum_le (range K) X Y (fun k _ => hX k) (fun k _ => hY k)
    (fun k _ => (hBound k).1) (fun k => C k / R) (fun k _ => (hBound k).2)
  change _ ≤ (∑ k ∈ range K, C k) * R⁻¹
  simpa only [div_eq_mul_inv, ← Finset.sum_mul] using hh

end Phi44.Proofs

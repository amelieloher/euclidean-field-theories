module

public import Phi44.Proofs.P1.OU.CriticalTestMean
public import Phi44.Proofs.P1.OU.ObservationCharacteristic

/-!
# The scalar moment input for changing lattice observation tests

The uniform one-time bounds apply at each of the rescaled observation
times, for every Schwartz test and choice of near radius.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Phi44.Proofs

/-- Uniform integrability and the scalar Green bound at the
nonnegative rescaled observation times. -/
@[expose] public def OUCriticalTestBound
    {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → Ω → Field) (P : Measure Ω) (B : ℝ) : Prop :=
  ∀ (s : ℝ≥0) (R : ℝ), 0 < R → ∀ (f : SchwartzTestFn) (A : ℝ), 0 ≤ A →
    (∀ᵐ y ∂volume, |f y| ≤ A) → ∀ d > (0 : ℝ),
    (∀ᵐ w ∂P, Integrable (fun y => f y * (R * φ (R ^ 2 * s) w (floorSite R y)))) ∧
    Integrable (rescaledTested φ R f s) P ∧
      (∫ w, |rescaledTested φ R f s w| ∂P) ≤
        Real.sqrt (B * ouGreenTestBound A (∫ y, |f y|) d)

/-- Stationarity and the critical-field Green bound provide the
moment input for every list of observation tests. -/
public theorem ou_critical_test_bound (hCrit : CriticalPoint.Stmt)
    (hRev : CriticalLangevinStationaryReversible.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ g ∈ Ioo 0 g₀,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
      IsCriticalLangevin g ξ φ P → OUCriticalTestBound φ P B := by
  obtain ⟨d, hd, B, hB, hMean⟩ := ou_critical_cell_mean hCrit
  obtain ⟨e, he, hStat⟩ := hRev
  refine ⟨min d e, lt_min hd he, B, hB, ?_⟩
  intro g hg Ω _ P _ ξ φ hφ s R hR f A hA hSup r hr
  have hstat := ((hStat g ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩).2 Ω P ξ φ hφ).1
  have hLaw := ou_stationary_critical_hasLaw hstat hφ.initial_law (show 0 ≤ R ^ 2 * (s : ℝ) by positivity)
  exact hMean g ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩ hLaw hR f f.integrable A hA hSup r hr

/-- Every member of a finite Schwartz list can be tested absolutely
when the uniform moment input holds. -/
public theorem ou_critical_test_bound_integrable
    {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → Ω → Field) (P : Measure Ω) {B : ℝ}
    (h : OUCriticalTestBound φ P B) (s : ℝ≥0) {R : ℝ} (hR : 0 < R) (f : SchwartzTestFn) :
    (∀ᵐ w ∂P, Integrable (fun y => f y * (R * φ (R ^ 2 * s) w (floorSite R y)))) :=
  (h s R hR f (SchwartzMap.seminorm ℝ 0 0 f) (apply_nonneg _ _)
    (Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f y) 1 zero_lt_one).1

end Phi44.Proofs

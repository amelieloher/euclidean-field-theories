module

public import Phi44.Proofs.P1.OU.ObservationCharacteristic
import Phi44.Proofs.P1.OU.CellTestIntegrability

/-!
# Replacing the Schwartz tests in finite observation lists

Linearity of the actual tested integrals converts a bound on the
difference test to a bound on the characteristic error.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- Uniform integrability and a first-moment estimate on difference
tests control replacement in a critical observation list. -/
public theorem ou_critical_char_replacement
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : ℝ → Ω → Field) (K : ℕ) (t : ℕ → ℝ≥0) (f g : ℕ → SchwartzTestFn) (R : ℝ)
    (hX : ∀ k ∈ range K, AEMeasurable (φ (R ^ 2 * t (k + 1))) P)
    (hI : ∀ k ∈ range K, ∀ h : SchwartzTestFn, ∀ᵐ w ∂P,
      Integrable (fun y => h y * (R * φ (R ^ 2 * t (k + 1)) w (floorSite R y))))
    (δ : ℕ → ℝ)
    (hB : ∀ k ∈ range K, Integrable (rescaledTested φ R (f k - g k) (t (k + 1))) P ∧
      (∫ w, |rescaledTested φ R (f k - g k) (t (k + 1)) w| ∂P) ≤ δ k) :
    ‖ouCriticalObservationChar φ P K t f R - ouCriticalObservationChar φ P K t g R‖ ≤ ∑ k ∈ range K, δ k := by
  let X := fun k => rescaledTested φ R (f k) (t (k + 1))
  let Y := fun k => rescaledTested φ R (g k) (t (k + 1))
  let Z := fun k => rescaledTested φ R (f k - g k) (t (k + 1))
  have he (k : ℕ) (hk : k ∈ range K) : (fun w => X k w - Y k w) =ᵐ[P] Z k := by
    filter_upwards [hI k hk (f k), hI k hk (g k)] with w hf hg
    unfold X Y Z rescaledTested
    simp only [sub_apply, sub_mul, integral_sub hf hg]
  have hXm k hk : AEStronglyMeasurable (X k) P :=
    ou_cell_test_aestronglyMeasurable (hX k hk) R (f k) (hI k hk (f k))
  have hYm k hk : AEStronglyMeasurable (Y k) P :=
    ou_cell_test_aestronglyMeasurable (hX k hk) R (g k) (hI k hk (g k))
  refine ou_characteristic_sum_le (range K) X Y hXm hYm (fun k hk => (hB k hk).1.congr (he k hk).symm)
    δ fun k hk => ?_
  rw [integral_congr_ae ((he k hk).mono fun _ hz => congrArg abs hz)]
  exact (hB k hk).2

/-- Mean bounds for the difference tests control replacement in a
continuum observation list. -/
public theorem ou_linear_char_replacement
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Φ : ℝ → Ω → RealDistribution) (K : ℕ) (t : ℕ → ℝ≥0) (f g : ℕ → SchwartzTestFn)
    (hm : ∀ k ∈ range K, ∀ h : SchwartzTestFn, AEStronglyMeasurable (fun w => Φ (t (k + 1)) w h) P)
    (δ : ℕ → ℝ) (hB : ∀ k ∈ range K, Integrable (fun w => Φ (t (k + 1)) w (f k - g k)) P ∧
      (∫ w, |Φ (t (k + 1)) w (f k - g k)| ∂P) ≤ δ k) :
    ‖ouLinearObservationChar Φ P K t f - ouLinearObservationChar Φ P K t g‖ ≤ ∑ k ∈ range K, δ k := by
  have he (k : ℕ) (w : Ω) : Φ (t (k + 1)) w (f k - g k) = Φ (t (k + 1)) w (f k) -
      Φ (t (k + 1)) w (g k) := map_sub _ _ _
  apply ou_characteristic_sum_le (range K) (fun k w => Φ (t (k + 1)) w (f k))
    (fun k w => Φ (t (k + 1)) w (g k)) (fun k hk => hm k hk (f k)) (fun k hk => hm k hk (g k))
    (fun k hk => (hB k hk).1.congr (Eventually.of_forall (he k))) δ
  intro k hk
  simpa only [← he] using (hB k hk).2

end Phi44.Proofs

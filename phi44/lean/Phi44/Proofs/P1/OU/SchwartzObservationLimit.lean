module

public import Phi44.Proofs.P1.OU.CompactObservationLimit
public import Phi44.Proofs.P1.OU.CompactFourierApproximation
import Phi44.Proofs.P1.OU.ObservationReplacement

/-!
# Removing the upper Fourier cutoff in the observation limit

Expanding the compact cutoff gives Schwartz convergence on the
continuum side. The same approximation has small spatial L¹ and
supremum norms, giving a uniform lattice error.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- Compact-frequency characteristic convergence extends to arbitrary
finite lists of real Schwartz tests. -/
public theorem ou_schwartz_observation_limit
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (φ : ℝ → Ω → Field) {B : ℝ} (hB : 0 ≤ B) (hTest : OUCriticalTestBound φ P B)
    (hmφ : ∀ s, 0 ≤ s → AEMeasurable (φ s) P)
    (Φ : ℝ → Ω' → RealDistribution)
    (hmΦ : ∀ (s : ℝ≥0) (f : SchwartzTestFn), AEStronglyMeasurable (fun w => Φ s w f) P')
    (K : ℕ) (t : ℕ → ℝ≥0)
    (hCompact : ∀ (f : ℕ → SchwartzTestFn) (F : ℝ),
      (∀ j q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ F) →
      Tendsto (ouCriticalObservationChar φ P K t f) atTop (𝓝 (ouLinearObservationChar Φ P' K t f)))
    (f : ℕ → SchwartzTestFn) :
    Tendsto (ouCriticalObservationChar φ P K t f) atTop (𝓝 (ouLinearObservationChar Φ P' K t f)) := by
  apply ou_tendsto_char_of_approx
  intro ε hε
  let c := Real.sqrt (B * (ouTestGreenUnit + 1))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  let δ := ε / (1 + K * c)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hErr := (eventually_all_finset (range K)).mpr (fun j _ => ou_compact_approx_error (f j) δ hδ)
  let g := fun r j => ouCompactApprox r (f j)
  have hΦ := ou_linear_observation_char_tendsto Φ K t (fun k h => hmΦ (t (k + 1)) h)
    g f (fun k _ => ou_compact_approx_tendsto (f k))
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r, ⟨hr, hErr⟩, hΦErr⟩ := ((hPos.and hErr).and
    (hΦ.eventually (Metric.ball_mem_nhds _ hε))).exists
  have hr₀ : 0 < r := hr
  have hg (j : ℕ) (q : Fin 4 → ℝ) (hq : ouAngularFourier (g r j) q ≠ 0) : euclidNorm q ≤ 4 * Real.pi / r :=
    ou_compact_approx_support (f j) hr₀ q hq
  refine ⟨ouCriticalObservationChar φ P K t (g r), ouLinearObservationChar Φ P' K t (g r),
    hCompact (g r) _ hg, ?_, by simpa only [dist_eq_norm] using hΦErr⟩
  have hSmall : (∑ _j ∈ range K, c * δ) < ε := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    have h := div_mul_cancel₀ ε (show (1 + (K : ℝ) * c) ≠ 0 by positivity)
    dsimp [δ]
    have hh := div_pos hε (show 0 < 1 + (K : ℝ) * c by positivity)
    linarith only [h, hh, show (↑K : ℝ) * (c * (ε / (1 + (K : ℝ) * c))) =
      ε / (1 + (K : ℝ) * c) * (1 + (K : ℝ) * c) - ε / (1 + (K : ℝ) * c) by ring]
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  refine (ou_critical_char_replacement φ K t f (g r) R
    (fun j _ => hmφ _ (by positivity))
    (fun j _ h => ou_critical_test_bound_integrable φ P hTest (t (j + 1)) hR h)
    (fun _ => c * δ) (fun j hj => ?_)).trans_lt hSmall
  let h := f j - g r j
  have h1 : (∫ y, |h y|) ≤ δ := (hErr j hj).1.le
  have hSup : ∀ᵐ y ∂volume, |h y| ≤ δ := Eventually.of_forall fun y => ((hErr j hj).2 y).le
  have hh := hTest (t (j + 1)) R hR h δ hδ.le hSup 1 zero_lt_one
  refine ⟨hh.2.1, hh.2.2.trans ?_⟩
  have hEnergy : ouGreenTestBound δ (∫ y, |h y|) 1 ≤ (ouTestGreenUnit + 1) * δ ^ 2 := by
    refine (ou_green_test_bound_mono (d := 1) hδ.le (integral_nonneg fun _ => abs_nonneg _) h1).2.trans_eq ?_
    unfold ouGreenTestBound
    simp only [one_pow, inv_one, one_mul]
    ring
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEnergy hB)).trans_eq ?_
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hB (add_nonneg ou_testGreenUnit_nonneg zero_le_one)),
    Real.sqrt_sq hδ.le]

end Phi44.Proofs

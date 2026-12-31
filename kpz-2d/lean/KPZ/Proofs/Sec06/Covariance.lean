module

public import KPZ.Statements.Sec06.Covariance
public import KPZ.Statements.Sec06.Functions
public import KPZ.Statements.Sec06.ObservationExpansion
public import KPZ.Statements.Sec10.Decay
import KPZ.Proofs.Sec06.Covariance.LocalExpansion
import KPZ.Proofs.Sec06.Covariance.Identification
import KPZ.Proofs.Sec06.Covariance.Decay
import KPZ.Proofs.Sec06.Covariance.PlaneLimit
import KPZ.Proofs.Sec06.Covariance.Reexpand
import KPZ.Proofs.Foundations.MeasurementIntegrals

/-! Lemma 6.10, the covariance expansion at one distance. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open CovarianceExpansion Foundations

/-- The covariance expansion from bounded covariance decay, the sampled
function approximation and the observation expansion. -/
public theorem smoothedCovarianceExpansion_of (h1 : BoundedCovarianceDecay.Stmt)
    (h2 : SampledFunctionExpansion.Stmt) (h3 : ObservationExpansion.Stmt) :
    SmoothedCovarianceExpansion.Stmt := by
  classical
  intro η k hk
  obtain ⟨E⟩ := evaluateObservations h3 η k
  obtain ⟨u₀, α₀, C₀, hu₀, hα₀, hC₀, hLocal⟩ := local_covariance_expansion hk E h2
  obtain ⟨θ, α₁, C₁, hθ, hα₁, hC₁, hCompare⟩ := compare_original_coefficients E
  let α := max α₀ α₁
  let C := C₀ + C₁
  let S := Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)
  let A (d : ℝ) (l : ℝ≥0∞) (j : ℕ) :=
    if d ∈ Ioc (0 : ℝ) 1 ∧ 1 ≤ l ∧ l < ⊤ then S.indicator (torusCoefficient E d l j)
    else fun _ => 0
  let B (j : ℕ) := S.indicator (planeCoefficient E j)
  have heA {d : ℝ} {l : ℝ≥0∞} {t : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
      (hl : 1 ≤ l) (hlt : l < ⊤) (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) (y : Plane) :
      A d l j (t, y) = torusCoefficient E d l j (t, y) := by
    have he : A d l j = S.indicator (torusCoefficient E d l j) :=
      ite_eq_left ⟨hd, hl, hlt⟩
    rw [he]
    exact indicator_of_mem (show (t, y) ∈ S from ⟨ht, mem_univ y⟩) _
  have heB {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) (y : Plane) :
      B j (t, y) = planeCoefficient E j (t, y) :=
    indicator_of_mem (show (t, y) ∈ S from ⟨ht, mem_univ y⟩) _
  have hIdentify {d : ℝ} {l : ℝ≥0∞} (hd : d ∈ Ioc (0 : ℝ) 1)
      (hl : 1 ≤ l) (hlt : l < ⊤) :
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, torusCoefficient E d l 1 (t, y) =
        linearSmoothedCovariance η d l t y) ∧
        ∀ j ≤ k, Measurable (fun z : Icc (0 : ℝ) 1 × Plane =>
          torusCoefficient E d l j (z.1, z.2)) := by
    apply identify_coefficients η k hk u₀ hu₀ d hd l hl hlt (torusCoefficient E d l)
      (fun t _ y => torusCoefficient_zero E d l (t, y))
    intro t ht y
    refine ⟨C₀ * (1 + torusNorm l y) ^ α₀, ?_⟩
    intro Ω _ P _ ξ hξ v hv μ hμ
    exact hLocal Ω P l ξ hξ hl hlt d v hv μ hμ t ht y
  have hDecay := torus_coefficients_decay h1 η k hu₀ hα₀ hC₀ (torusCoefficient E)
    (fun {_ _ t} _ _ _ _ y => torusCoefficient_zero E _ _ (t, y)) hLocal
  have hPlane := plane_coefficients_limit hθ (torusCoefficient E) (planeCoefficient E) k
    (fun _ ht _ hd _ hl hlt y j hj => hCompare hd hl hlt ht y j hj)
    (fun _ hd _ hl hlt => (hIdentify hd hl hlt).2)
  have hC : 0 < C := add_pos hC₀ hC₁
  have hMax (r : ℝ) (hr : 1 ≤ r) {a c : ℝ} (ha : a ≤ α) (hc₀ : 0 ≤ c) (hc : c ≤ C) :
      c * r ^ a ≤ C * r ^ α :=
    mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hr ha)
      (Real.rpow_nonneg (zero_le_one.trans hr) _) hC.le
  refine ⟨u₀, θ, α, C, hu₀, hθ, zero_lt_one.trans_le (hα₀.trans (le_max_left _ _)), hC,
    A, B, ?_, ?_, ?_, ?_⟩
  · intro j _ hj
    refine ⟨measurable_time_indicator _ (hPlane.1 j hj), ?_⟩
    intro d l
    by_cases h : d ∈ Ioc (0 : ℝ) 1 ∧ 1 ≤ l ∧ l < ⊤
    · change Measurable (if _ then S.indicator (torusCoefficient E d l j) else fun _ => 0)
      rw [ite_eq_left h]
      exact measurable_time_indicator _ ((hIdentify h.1 h.2.1 h.2.2).2 j hj)
    · change Measurable (if _ then S.indicator (torusCoefficient E d l j) else fun _ => 0)
      rw [ite_eq_right h]
      exact measurable_const
  · intro t ht d hd hd₁ l hl hlt y
    have hd' : d ∈ Ioc (0 : ℝ) 1 := ⟨hd, hd₁⟩
    refine ⟨(heA hd' hl hlt ht 1 y).trans ((hIdentify hd' hl hlt).1 t ht y), ?_⟩
    intro j _ hj
    rw [heA hd' hl hlt ht, heB ht]
    exact (hCompare hd' hl hlt ht y j hj).trans (mul_le_mul_of_nonneg_right
      (hMax _ (le_add_of_nonneg_right Metric.infDist_nonneg) (le_max_right _ _) hC₁.le
        (le_add_of_nonneg_left hC₀.le)) (by positivity))
  · intro q hq
    obtain ⟨D, hD, hDtor⟩ := hDecay q hq
    have hDpla := hPlane.2 q D hDtor
    refine ⟨D, hD, ?_⟩
    intro j _ hj t ht y
    refine ⟨by rw [heB ht]; exact hDpla j hj t ht y, ?_⟩
    intro d hd hd₁ l hl hlt
    rw [heA ⟨hd, hd₁⟩ hl hlt ht]
    exact hDtor j hj t ht y d ⟨hd, hd₁⟩ l hl hlt
  · intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ κ
    have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hw.d_pos, hw.d_le_one⟩
    have hI := (stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt d hd v hw.v_pos μ hμ).2.1
      1 1 one_pos zero_le_one
    have hTime : scaledObservationTimeLaw 1 = observationTimeLaw := by
      rw [scaledObservationTimeLaw]
      simp only [one_mul, Measure.map_id']
    refine ⟨by simpa only [hTime] using hI.2.1, by simpa only [hTime] using hI.2.2.1, ?_⟩
    intro t ht y u r hlog
    have hA (j : ℕ) : A d l j (t, y) = torusCoefficient E d l j (t, y) := heA hd hl hlt ht j y
    simp_rw [hA]
    have he := hLocal Ω P l ξ hξ hl hlt d v hw μ hμ t ht y hlog
    rw [expansionPolynomial_eq_positive _ (torusCoefficient_zero E d l (t, y))] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (hMax _ (le_add_of_nonneg_right Metric.infDist_nonneg) (le_max_left _ _) hC₀.le
        (le_add_of_nonneg_right hC₁.le)) (pow_nonneg hw.coupling_pos.le _))

end KPZ

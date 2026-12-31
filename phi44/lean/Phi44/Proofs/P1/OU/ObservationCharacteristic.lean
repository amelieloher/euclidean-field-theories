module

public import Phi44.Defs.P1b.Dynamics
public import Phi44.Proofs.P1.OU.HeatObservableErrors
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Characteristic integrals of the finite observation lists

Uniform errors between finite observation lists transfer convergence
of their characteristic integrals.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- Characteristic integral for a finite sum of critical cell tests. -/
@[expose] public noncomputable def ouCriticalObservationChar
    {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → Ω → Field) (P : Measure Ω)
    (K : ℕ) (t : ℕ → ℝ≥0) (f : ℕ → SchwartzTestFn) (R : ℝ) : ℂ :=
  ∫ w, Complex.exp (((∑ k ∈ range K, rescaledTested φ R (f k) (t (k + 1)) w : ℝ) : ℂ) * Complex.I) ∂P

/-- Characteristic integral for a finite sum of continuum tests. -/
@[expose] public noncomputable def ouLinearObservationChar
    {Ω : Type*} [MeasurableSpace Ω] (Φ : ℝ → Ω → RealDistribution) (P : Measure Ω)
    (K : ℕ) (t : ℕ → ℝ≥0) (f : ℕ → SchwartzTestFn) : ℂ :=
  ∫ w, Complex.exp (((∑ k ∈ range K, Φ (t (k + 1)) w (f k) : ℝ) : ℂ) * Complex.I) ∂P

/-- Characteristic convergence is preserved by approximations with
uniformly small input and limiting errors. -/
public theorem ou_tendsto_char_of_approx {ι : Type*} {l : Filter ι}
    (X : ι → ℂ) (z : ℂ)
    (hApprox : ∀ ε > (0 : ℝ), ∃ (Y : ι → ℂ) (w : ℂ), Tendsto Y l (𝓝 w) ∧
      (∀ᶠ i in l, ‖X i - Y i‖ < ε) ∧ ‖w - z‖ < ε) :
    Tendsto X l (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y, w, hY, hXY, hw⟩ := hApprox (ε / 3) (by positivity)
  have he := (Metric.tendsto_nhds.mp hY) (ε / 3) (by positivity)
  filter_upwards [hXY, he] with i hi hy
  rw [← dist_eq_norm] at hi hw
  linarith only [dist_triangle (X i) (Y i) z, dist_triangle (Y i) w z, hi, hy, hw]

/-- At fixed times, the continuum characteristic integral is
continuous in each Schwartz test. -/
public theorem ou_linear_observation_char_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Φ : ℝ → Ω → RealDistribution) (K : ℕ) (t : ℕ → ℝ≥0)
    (hm : ∀ (k : ℕ), ∀ f : SchwartzTestFn, AEStronglyMeasurable (fun w => Φ (t (k + 1)) w f) P)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (f : ι → ℕ → SchwartzTestFn) (a : ℕ → SchwartzTestFn)
    (ha : ∀ k ∈ range K, Tendsto (fun i => f i k) l (𝓝 (a k))) :
    Tendsto (fun i => ouLinearObservationChar Φ P K t (f i)) l
      (𝓝 (ouLinearObservationChar Φ P K t a)) := by
  unfold ouLinearObservationChar
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun i => (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul_const _)).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ => hm k (f i k))
  · exact Eventually.of_forall fun i => Eventually.of_forall fun w =>
      (Complex.norm_exp_ofReal_mul_I _).le
  · exact integrable_const _
  · refine Eventually.of_forall fun w => ?_
    have he := tendsto_finsetSum (range K) fun k hk =>
      ((Φ (t (k + 1)) w).continuous.tendsto _).comp (ha k hk)
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const _)).tendsto _).comp he

end Phi44.Proofs

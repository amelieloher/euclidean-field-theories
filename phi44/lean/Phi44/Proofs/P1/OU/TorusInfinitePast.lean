module

public import Phi44.Proofs.P1.OU.ShiftedHeatEnergy
public import Phi44.Proofs.P1.OU.SampledTimeShift

/-!
# Sending the past endpoint to minus infinity on the tori

Stationarity moves the entire observation vector to the delayed
schedule. The finite past variance converges and the initial heat
error decays before the scale and volume thresholds are applied.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- Uniform finite past estimates on delayed stationary tori give the
Gaussian characteristic limit with the full backward heat variance. -/
public theorem ou_torus_heat_limit_from_delays
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] (mass : ℕ → ℝ) {g : ℝ} (hg : 0 < g)
    {K : ℕ} (t : ℕ → ℝ≥0) (ht : Monotone t)
    {η ν a B : ℝ} (hη : 0 < η) (hν : 0 < ν) (ha : 0 < a)
    (f : ℕ → SchwartzTestFn)
    (hs : ∀ j ∈ range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a B) :
    let Q := Real.sqrt ((K : ℝ) * ∑ j ∈ range K, ((∫ z, f j z ^ 2) + 1))
    let S := Real.sqrt ((ν / 2 * a ^ 2)⁻¹)
    let κ := η * ν
    let W := fun s => ∫ p, ‖ouSpectralHeat (range K) κ (fun j => (t (j + 1) : ℝ))
      (fun j => ouRealSchwartzFourier (f j)) s p‖ ^ 2
    let V := fun n : ℕ => 2 * η * ∫ s in -(n : ℝ)..(t K : ℝ), W s
    let Y := fun (R : ℝ) M {Ω : Type} (φ : ℝ → Ω → TorusField (L M)) (n : ℕ) (w : Ω) =>
      (∑ k ∈ range K, ∑ j, ouSampledCoeff (f k) R j *
        wave j (φ (R ^ 2 * ((t (k + 1) : ℝ) + n)) w)).re
    (∀ n : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ᶠ M in atTop,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × TorusSite (L M) → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField (L M)),
        IsTorusLangevinSolution (L M) (mass M) g (torusGibbs (L M) (mass M) g) ξ φ P →
      ‖(∫ w, Complex.exp ((Y R M φ n w : ℂ) * Complex.I) ∂P) - (Real.exp (-V n / 2) : ℂ)‖ ≤
        δ + S * (Real.exp (-(κ * a ^ 2) * ((t 1 : ℝ) + n)) * Q)) →
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ᶠ M in atTop,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × TorusSite (L M) → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField (L M)),
        IsTorusLangevinSolution (L M) (mass M) g (torusGibbs (L M) (mass M) g) ξ φ P →
        ‖(∫ w, Complex.exp ((Y R M φ 0 w : ℂ) * Complex.I) ∂P) -
          (Real.exp (-ouSpectralHeatVariance (range K) η ν (fun j => t (j + 1)) f / 2) : ℂ)‖ < ε := by
  intro Q S κ W V Y hEst ε hε
  let Vlimit := ouSpectralHeatVariance (range K) η ν (fun j => t (j + 1)) f
  have hκ : 0 < κ := mul_pos hη hν
  have hSup (j : ℕ) (hj : j ∈ range K) (p : Space) (hp : ouRealSchwartzFourier (f j) p ≠ 0) :
      a ^ 2 ≤ ouHeatSymbol4 p := ou_real_schwartz_symbol_lower (f j) ha (hs j hj) p hp
  have hi : Integrable W :=
    (ou_spectral_heat_energy_integrable (range K) hκ (sq_pos_of_pos ha)
      (fun j => (t (j + 1) : ℝ)) _ hSup).integral_prod_left
  have hV : Tendsto V atTop (𝓝 Vlimit) :=
    (ou_spectral_heat_past_limit (range K) κ (fun j => (t (j + 1) : ℝ))
      (fun j => ouRealSchwartzFourier (f j)) (t K)
      (fun j hj => NNReal.coe_le_coe.mpr (ht (mem_range.mp hj))) hi).const_mul _
  have hVa : Tendsto (fun n => (Real.exp (-V n / 2) : ℂ)) atTop (𝓝 (Real.exp (-Vlimit / 2) : ℂ)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).continuousAt.tendsto.comp hV
  let e := fun n : ℕ => S * (Real.exp (-(κ * a ^ 2) * ((t 1 : ℝ) + n)) * Q)
  have he : Tendsto e atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h₂ : Tendsto (fun n : ℕ => (t 1 : ℝ) + n) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [tendsto_atTop.mp h₁ (b - (t 1 : ℝ))] with i hi
      linarith
    have h₃ : Tendsto (fun n : ℕ => -(κ * a ^ 2) * ((t 1 : ℝ) + n)) atTop atBot := by
      have hh := h₂.const_mul_atTop (show 0 < κ * a ^ 2 by positivity)
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hh
    simpa only [e, Function.comp_def, zero_mul, mul_zero] using ((Real.tendsto_exp_atBot.comp h₃).mul_const Q).const_mul S
  obtain ⟨n, hn₁, hn₂⟩ := ((he.eventually_lt_const (show 0 < ε / 3 by positivity)).and
    (hVa.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity)))).exists
  have hn₂' : ‖(Real.exp (-V n / 2) : ℂ) - (Real.exp (-Vlimit / 2) : ℂ)‖ < ε / 3 := by simpa only [dist_eq_norm] using hn₂
  filter_upwards [hEst n (ε / 3) (by positivity)] with R hR
  filter_upwards [hR] with M hM Ω _ P _ ξ φ hφ
  have hShift := ou_sampled_torus_char_time_shift hRev hg hφ K (fun k => R ^ 2 * t (k + 1))
    (R ^ 2 * t K) (R ^ 2 * n) (by positivity) (by positivity)
    (fun k hk => ⟨by positivity, mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (ht (mem_range.mp hk))) (sq_nonneg _)⟩)
    (fun k => ouSampledCoeff (f k) R)
  have hEq : (∫ w, Complex.exp ((Y R M φ n w : ℂ) * Complex.I) ∂P) =
      ∫ w, Complex.exp ((Y R M φ 0 w : ℂ) * Complex.I) ∂P := by
    simpa only [Y, mul_add, Nat.cast_zero, mul_zero, add_zero] using hShift
  rw [← hEq, ← dist_eq_norm]
  refine (dist_triangle _ (Real.exp (-V n / 2) : ℂ) _).trans_lt ?_
  simp only [dist_eq_norm]
  have hh := hM Ω P ξ φ hφ
  linarith only [hh, hn₁, hn₂']

end Phi44.Proofs

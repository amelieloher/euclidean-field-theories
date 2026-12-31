module

public import Phi44.Proofs.S9.Crit.AtomicSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Testing the dispersion-weighted spectral measures at the phase boundary,
paper line 2896. Weighting by the dispersion makes the tests continuous
even at zero momentum. -/

open Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

private theorem symbol_nonnegative (p : Fin 4 → ℝ) : 0 ≤ latticeSymbol p :=
  mul_nonneg two_pos.le (sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one (p k)))

private noncomputable def boundedSymbol : BoundedContinuousFunction (Fin 4 → ℝ) ℝ≥0 := by
  apply BoundedContinuousFunction.nnrealPart
  refine BoundedContinuousFunction.ofNormedAddCommGroup latticeSymbol ?_ 16 ?_
  · unfold latticeSymbol
    fun_prop
  · intro p
    rw [Real.norm_of_nonneg (symbol_nonnegative p), latticeSymbol]
    have h : (∑ k : Fin 4, (1 - Real.cos (p k))) ≤ ∑ _ : Fin 4, (2 : ℝ) :=
      sum_le_sum fun k _ => by linarith only [Real.neg_one_le_cos (p k)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith only [h]

private theorem boundedSymbol_apply (p : Fin 4 → ℝ) :
    (boundedSymbol p : ℝ≥0∞) = ENNReal.ofReal (latticeSymbol p) := rfl

/-- Uniform two-sided bounds on the regularized, discrete spectral weights
pass to the dispersion-weighted weak limit. -/
public theorem critical_weightedSpectrum_bounds (hR : RiemannSum.ofCellOscillation.Stmt)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) (hEven : ∀ n, Even (L n))
    {w : ∀ n, TorusSite (L n) → ℝ} (hw : ∀ n j, 0 ≤ w n j)
    {τ : ℕ → ℝ} (hτ : ∀ n, 0 ≤ τ n) (hτlim : Tendsto τ atTop (𝓝 0))
    {c : ℝ} (hc : 0 ≤ c)
    (hlo : ∀ᶠ n in atTop, ∀ j, c ≤ (latticeSymbol (criticalCenteredMomentum j) + τ n) * w n j)
    (hhi : ∀ᶠ n in atTop, ∀ j, latticeSymbol (criticalCenteredMomentum j) * w n j ≤ 1)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {μ : FiniteMeasure (Fin 4 → ℝ)}
    (hμ : Tendsto (fun n => criticalAtomicSpectrum (L n) (w n)) l (𝓝 μ)) :
    let ν := (μ : Measure (Fin 4 → ℝ)).withDensity (fun p => ENNReal.ofReal (latticeSymbol p))
    ENNReal.ofReal c • (criticalBrillouinMeasure : Measure (Fin 4 → ℝ)) ≤ ν ∧
      ν ≤ criticalBrillouinMeasure := by
  let X := Fin 4 → ℝ
  let ρ := criticalBrillouinMeasure
  let μs (n : ℕ) := criticalAtomicSpectrum (L n) (w n)
  let ρs (n : ℕ) := criticalAtomicSpectrum (L n) 1
  let ν := (μ : Measure X).withDensity (fun p => ENNReal.ofReal (latticeSymbol p))
  change ENNReal.ofReal c • (ρ : Measure X) ≤ ν ∧ ν ≤ ρ
  have hmω : Measurable (fun p => ENNReal.ofReal (latticeSymbol p)) := by
    have hh : Measurable fun p => (boundedSymbol p : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp boundedSymbol.continuous.measurable
    simpa only [boundedSymbol_apply] using hh
  let : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [← boundedSymbol_apply]
    exact boundedSymbol.lintegral_lt_top_of_nnreal μ⟩
  have hρ : Tendsto ρs l (𝓝 ρ) := (critical_atomic_uniform_limit hR hL hEven).mono_left hl
  have hweighted (F : BoundedContinuousFunction X ℝ≥0) :
      ∫⁻ p, (F p : ℝ≥0∞) ∂ν = ∫⁻ p, (↑((boundedSymbol * F) p) : ℝ≥0∞) ∂μ := by
    have hF : Measurable fun p => (F p : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp F.continuous.measurable
    dsimp only [ν]
    rw [lintegral_withDensity_eq_lintegral_mul _ hmω hF]
    apply lintegral_congr
    intro p
    simp only [BoundedContinuousFunction.mul_apply, ENNReal.coe_mul, boundedSymbol_apply, Pi.mul_apply]
  have hτ' : Tendsto (fun n => ENNReal.ofReal (τ n)) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hτlim.mono_left hl)
  have he (n : ℕ) (F : BoundedContinuousFunction X ℝ≥0) :
      (∫⁻ p, (↑((boundedSymbol * F) p) : ℝ≥0∞) ∂μs n) +
        ENNReal.ofReal (τ n) * (∫⁻ p, (F p : ℝ≥0∞) ∂μs n) =
      ∑ j : TorusSite (L n), ENNReal.ofReal ((L n : ℝ)⁻¹ ^ 4 *
        ((latticeSymbol (criticalCenteredMomentum j) + τ n) * w n j)) * (F (criticalCenteredMomentum j) : ℝ≥0∞) := by
    rw [critical_atomic_lintegral, critical_atomic_lintegral, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    let p := criticalCenteredMomentum j
    let a := (L n : ℝ)⁻¹ ^ 4 * w n j
    have hω := symbol_nonnegative p
    have ha : 0 ≤ a := mul_nonneg (by positivity) (hw n j)
    change ENNReal.ofReal a * (↑((boundedSymbol * F) p) : ℝ≥0∞) +
      ENNReal.ofReal (τ n) * (ENNReal.ofReal a * (F p : ℝ≥0∞)) = _
    simp only [BoundedContinuousFunction.mul_apply, ENNReal.coe_mul, boundedSymbol_apply]
    rw [← mul_assoc (ENNReal.ofReal a) (ENNReal.ofReal (latticeSymbol p)),
      ← mul_assoc (ENNReal.ofReal (τ n)), mul_comm (ENNReal.ofReal (τ n)) (ENNReal.ofReal a),
      ← add_mul, ← mul_add, ← ENNReal.ofReal_add hω (hτ n), ← ENNReal.ofReal_mul ha]
    congr 2
    dsimp only [a, p]
    ring
  let : IsFiniteMeasure (ENNReal.ofReal c • (ρ : Measure X)) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  constructor
  · apply critical_measure_le_from_tests
    intro F
    rw [lintegral_smul_measure, smul_eq_mul, hweighted]
    have hξ := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ) F
    have hξtop := (F.lintegral_lt_top_of_nnreal μ).ne
    have hdecay := ENNReal.Tendsto.mul hτ' (Or.inr hξtop) hξ (Or.inr ENNReal.zero_ne_top)
    have hlim := ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ) (boundedSymbol * F)).add hdecay
    simp only [zero_mul, add_zero] at hlim
    apply le_of_tendsto_of_tendsto
      (ENNReal.Tendsto.const_mul ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hρ) F)
        (Or.inr ENNReal.ofReal_ne_top))
      hlim
    filter_upwards [hlo.filter_mono hl] with n hn
    rw [he n F, critical_atomic_lintegral, mul_sum]
    apply sum_le_sum
    intro j _
    simp only [Pi.one_apply, mul_one]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hn j) (by positivity)
  · apply critical_measure_le_from_tests
    intro F
    rw [hweighted]
    apply le_of_tendsto_of_tendsto
      ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ) (boundedSymbol * F))
      ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hρ) F)
    filter_upwards [hhi.filter_mono hl] with n hn
    rw [critical_atomic_lintegral, critical_atomic_lintegral]
    apply sum_le_sum
    intro j _
    simp only [BoundedContinuousFunction.mul_apply, ENNReal.coe_mul, boundedSymbol_apply, Pi.one_apply, mul_one]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hw n j))]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (L n : ℝ)⁻¹ ^ 4 * (latticeSymbol (criticalCenteredMomentum j) * w n j) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hn j) (by positivity : 0 ≤ (L n : ℝ)⁻¹ ^ 4)

end Phi44.Proofs

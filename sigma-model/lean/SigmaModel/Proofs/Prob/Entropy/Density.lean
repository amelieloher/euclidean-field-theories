module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import SigmaModel.Proofs.Entropy.KL.BoundedTests

/-!
# Positive bounded densities (P2:L5870–5873, P2:L5937–5939)
Integrability and the log-likelihood formula for bounded density ratios.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.ProbEntropy

variable {X : Type*} [MeasurableSpace X]

theorem integrable_between (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} {a b : ℝ} (hf : Measurable f)
    (hb : ∀ x, a ≤ f x ∧ f x ≤ b) : Integrable f μ := by
  apply EntropyKL.integrable_bounded μ hf (M := max |a| |b|)
  intro x
  obtain ⟨hl, hu⟩ := hb x
  exact abs_le.mpr ⟨by linarith [le_max_left |a| |b|, neg_abs_le a],
    hu.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

theorem integrable_log_between (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} {a b : ℝ} (ha : 0 < a) (hf : Measurable f)
    (hb : ∀ x, a ≤ f x ∧ f x ≤ b) : Integrable (fun x => Real.log (f x)) μ :=
  integrable_between μ hf.log fun x =>
    ⟨Real.log_le_log ha (hb x).1, Real.log_le_log (ha.trans_le (hb x).1) (hb x).2⟩

theorem density_probability (ρ : Measure X)
    {p : X → ℝ} (hp : Integrable p ρ) (hpos : ∀ x, 0 ≤ p x)
    (hmass : (∫ x, p x ∂ρ) = 1) :
    IsProbabilityMeasure (ρ.withDensity fun x => ENNReal.ofReal (p x)) := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hp
      (Filter.Eventually.of_forall hpos), hmass, ENNReal.ofReal_one]

theorem klDiv_positive_densities (ρ : Measure X)
    (p q : X → ℝ) {a b : ℝ} (ha : 0 < a)
    (hp : Measurable p) (hq : Measurable q)
    (hpq : ∀ x, a ≤ p x ∧ p x ≤ b ∧ a ≤ q x ∧ q x ≤ b)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = ρ.withDensity fun x => ENNReal.ofReal (p x))
    (hν : ν = ρ.withDensity fun x => ENNReal.ofReal (q x)) :
    klDiv μ ν ≠ ∞ ∧ (klDiv μ ν).toReal =
      (∫ x, Real.log (p x) ∂μ) - (∫ x, Real.log (q x) ∂μ) := by
  have hd : Measurable (fun x => p x / q x) := hp.div hq
  have hrel : μ = ν.withDensity (fun x => ENNReal.ofReal (p x / q x)) := by
    rw [hμ, hν, ← withDensity_mul ρ hq.ennreal_ofReal hd.ennreal_ofReal]
    congr 1
    funext x
    have hqpos := ha.trans_le (hpq x).2.2.1
    have hppos := ha.trans_le (hpq x).1
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hqpos.le]
    congr 1
    field_simp
  have hac : μ ≪ ν := hrel ▸ withDensity_absolutelyContinuous _ _
  have hr : μ.rnDeriv ν =ᵐ[ν] fun x => ENNReal.ofReal (p x / q x) := by
    rw [hrel]
    exact Measure.rnDeriv_withDensity ν (hp.div hq).ennreal_ofReal
  have hlog : llr μ ν =ᵐ[μ] fun x => Real.log (p x) - Real.log (q x) := by
    filter_upwards [hac hr] with x hx
    have hp0 := ha.trans_le (hpq x).1
    have hq0 := ha.trans_le (hpq x).2.2.1
    simp only [llr, hx, ENNReal.toReal_ofReal (div_nonneg hp0.le hq0.le),
      Real.log_div hp0.ne' hq0.ne']
  have hip := integrable_log_between μ ha hp fun x => ⟨(hpq x).1, (hpq x).2.1⟩
  have hiq := integrable_log_between μ ha hq fun x => (hpq x).2.2
  have hi : Integrable (llr μ ν) μ := (hip.sub hiq).congr hlog.symm
  refine ⟨klDiv_ne_top hac hi, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hlog,
    integral_sub hip hiq]

end SigmaModel.ProbEntropy

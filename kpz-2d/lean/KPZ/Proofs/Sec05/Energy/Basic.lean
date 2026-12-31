module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Deterministic bounds for the maximiser energy

These are the initial bound and the change from pair density to energy in
Steps 2 and 4 of the proof of Proposition 5.10.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

public theorem pairing_eq_strength_mul (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (A B : Measure Plane) :
    pairing η d v l A B =
      v * (∫ y, ∫ z, periodize l (rescale d η.autocorr) (y - z) ∂B ∂A) := by
  simp only [pairing, torusPotential, periodize, pairPotential, tsum_mul_left,
    integral_const_mul]

public theorem pairDensity_nonneg (η : Mollifier) (r : ℝ) (l : ℝ≥0∞) (A : Measure Plane) :
    0 ≤ pairDensity η l r A :=
  integral_nonneg fun _ => integral_nonneg fun _ =>
    tsum_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _

public theorem pairDensity_le (η : Mollifier) {r : ℝ} (hr : 0 < r)
    {l : ℝ≥0∞} (hl : 0 < l) (hrl : ENNReal.ofReal r ≤ l)
    (A : Measure Plane) [IsProbabilityMeasure A] :
    pairDensity η l r A ≤ r⁻¹ ^ 2 * η.autocorr 0 := by
  let f := periodize l (rescale r η.autocorr)
  let C := rescale r η.autocorr 0
  have hc : Continuous f := resolvent_continuous_periodize_autocorr η hr hl
  have hb (x : Plane) := resolvent_periodize_autocorr_bounds η hr hl hrl x
  have hi (y : Plane) : Integrable (fun z => f (y - z)) A := by
    refine Integrable.mono' (integrable_const C) ?_ (ae_of_all _ fun z => ?_)
    · exact (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hb (y - z)).1]
      exact (hb (y - z)).2
  have hull (y : Plane) : (∫ z, f (y - z) ∂A) ≤ C := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (hi y) (integrable_const C) (fun z => (hb (y - z)).2)
  have hn (y : Plane) : 0 ≤ ∫ z, f (y - z) ∂A :=
    integral_nonneg fun z => (hb (y - z)).1
  have hf : Measurable fun p : Plane × Plane => f (p.1 - p.2) :=
    hc.measurable.comp (measurable_fst.sub measurable_snd)
  have houter : Integrable (fun y => ∫ z, f (y - z) ∂A) A := by
    refine Integrable.mono' (integrable_const C)
      hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn y)]
    exact hull y
  have he : C = r⁻¹ ^ 2 * η.autocorr 0 := by simp [C, rescale, inv_pow]
  simpa only [pairDensity, f, integral_const, probReal_univ, smul_eq_mul, one_mul, he] using
    integral_mono houter (integrable_const C) hull

public theorem probability_maximiser {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) (x : Plane) :
    IsProbabilityMeasure (maximiser s h x) := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  exact Foundations.HeightHeat.maximiser_probability hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) x

public theorem strength_gamma_le {η : Mollifier} {u₀ d v : ℝ}
    (hw : WeakCoupling η u₀ d v)
    (hid : ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      (2 * Real.pi)⁻¹ * Real.log (1 / e) < 1 / cutoffCoupling η v →
      1 / referenceCoupling η e v =
        1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (1 / e)) :
    v * gammaFactor η d v d ≤ referenceCoupling η d v := by
  obtain ⟨hscaled, heq⟩ := Kernel.coupling_at_radius hw le_rfl hw.d_le_one hid
  rw [div_self hw.d_pos.ne'] at hscaled heq
  exact (mul_le_mul_of_nonneg_right (Kernel.strength_le hscaled)
    (zero_le_one.trans (KPZ.one_le_gammaFactor hw hw.d_le_one))).trans_eq heq

end KPZ.Energy

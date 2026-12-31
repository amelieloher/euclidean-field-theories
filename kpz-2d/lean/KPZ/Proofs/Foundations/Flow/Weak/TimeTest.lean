module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time testing of an integrated equation

An absolutely continuous primitive of an integrable drift satisfies the
time integration by parts identity. The triangular integral proof uses no
pointwise differentiability of the drift.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

/-- Derivatives can be transferred from an indefinite integral onto its time test. -/
public theorem flowWeak_time_test {B ψ ψ' : ℝ → ℝ} {r t c : ℝ} (hrt : r ≤ t)
    (hB : IntervalIntegrable B volume r t) (hψ : ∀ q, HasDerivAt ψ (ψ' q) q)
    (hψ' : Continuous ψ') :
    let F (q : ℝ) := c + ∫ p in r..q, B p
    IntervalIntegrable (fun q => ψ' q * F q) volume r t ∧
      ψ t * F t - ψ r * F r = ∫ q in r..t, (ψ' q * F q + ψ q * B q) := by
  dsimp only
  let Q : Measure ℝ := volume.restrict (Icc r t)
  let : IsFiniteMeasure Q :=
    ⟨by simpa only [Q, Measure.restrict_apply_univ] using isCompact_Icc.measure_lt_top (μ := volume)⟩
  let F (q : ℝ) := c + ∫ p in r..q, B p
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let G (p : ℝ × ℝ) := S.indicator (fun p => B p.1 * ψ' p.2) p
  have hS : MeasurableSet S := (isClosed_le continuous_fst continuous_snd).measurableSet
  have hBi : Integrable B Q := (intervalIntegrable_iff_integrableOn_Icc_of_le hrt (enorm_lt_top.ne)).1 hB
  have hψi : Integrable ψ' Q := hψ'.continuousOn.integrableOn_compact isCompact_Icc
  have hG : Integrable G (Q.prod Q) := (hBi.mul_prod hψi).indicator hS
  have hQ : ∀ᵐ q ∂Q, q ∈ Icc r t := ae_restrict_mem measurableSet_Icc
  have hsect₁ : ∀ᵐ q ∂Q, (∫ p, G (p, q) ∂Q) = (∫ p in r..q, B p) * ψ' q := by
    filter_upwards [hQ] with q hq
    have hsec : (fun p => G (p, q)) = (Iic q).indicator (fun p => B p * ψ' q) := by
      funext p
      by_cases hp : p ≤ q
      · simp only [G, S, indicator_of_mem, hp, mem_ofPred_eq, mem_Iic]
      · simp only [G, S, indicator_of_notMem, hp, mem_ofPred_eq, mem_Iic, not_false_eq_true]
    have he : Iic q ∩ Icc r t = Icc r q := by
      ext p
      exact ⟨fun hp => ⟨hp.2.1, hp.1⟩, fun hp => ⟨hp.2, ⟨hp.1, hp.2.trans hq.2⟩⟩⟩
    dsimp only [Q]
    rw [hsec, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      he, integral_mul_const, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hq.1]
  have hsect₂ : ∀ᵐ p ∂Q, (∫ q, G (p, q) ∂Q) = B p * (ψ t - ψ p) := by
    filter_upwards [hQ] with p hp
    have hsec : (fun q => G (p, q)) = (Ici p).indicator (fun q => B p * ψ' q) := by
      funext q
      by_cases hq : p ≤ q
      · simp only [G, S, indicator_of_mem, hq, mem_ofPred_eq, mem_Ici]
      · simp only [G, S, indicator_of_notMem, hq, mem_ofPred_eq, mem_Ici, not_false_eq_true]
    have he : Ici p ∩ Icc r t = Icc p t := by
      ext q
      exact ⟨fun hq => ⟨hq.1, hq.2.2⟩, fun hq => ⟨hq.1, ⟨hp.1.trans hq.1, hq.2⟩⟩⟩
    dsimp only [Q]
    rw [hsec, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      he, integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hψ q) (hψ'.intervalIntegrable _ _)]
  have hi₁ := hG.integral_prod_right.congr hsect₁
  have hi₂ := hG.integral_prod_left.congr hsect₂
  have hswap : (∫ q, (∫ p in r..q, B p) * ψ' q ∂Q) = ∫ p, B p * (ψ t - ψ p) ∂Q := by
    rw [← integral_congr_ae hsect₁, ← integral_congr_ae hsect₂]
    exact (integral_integral_swap (f := fun p q => G (p, q)) hG).symm
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun q => (hψ q).continuousAt
  have hbψ : Integrable (fun q => ψ q * B q) Q := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψc.continuousOn
    refine (hBi.norm.const_mul C).mono' ((hψc.aestronglyMeasurable.mul hBi.1)) ?_
    filter_upwards [hQ] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC q hq) (norm_nonneg _)
  have hsum (q : ℝ) : ψ' q * F q = c * ψ' q + (∫ p in r..q, B p) * ψ' q := by
    dsimp only [F]
    ring
  have hi : Integrable (fun q => ψ' q * F q) Q := by
    refine ((hψi.const_mul c).add hi₁).congr (Eventually.of_forall fun q => ?_)
    exact (hsum q).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hrt).2 hi, ?_⟩
  change ψ t * F t - ψ r * F r = _
  rw [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
  change _ = ∫ q, ψ' q * F q + ψ q * B q ∂Q
  rw [integral_add hi hbψ]
  simp_rw [hsum]
  rw [integral_add (hψi.const_mul c) hi₁, hswap, integral_const_mul]
  have hψJ : (∫ q, ψ' q ∂Q) = ψ t - ψ r := by
    dsimp only [Q]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hψ q) (hψ'.intervalIntegrable _ _)]
  have hsplit : (∫ p, B p * (ψ t - ψ p) ∂Q) =
      ψ t * (∫ q, B q ∂Q) - ∫ q, ψ q * B q ∂Q := by
    simp_rw [mul_sub, mul_comm (B _) (ψ _)]
    rw [integral_sub (hBi.const_mul _) hbψ, integral_const_mul]
  rw [hψJ, hsplit]
  simp only [F, intervalIntegral.integral_same, add_zero, intervalIntegral.integral_of_le hrt]
  rw [← integral_Icc_eq_integral_Ioc]
  change ψ t * (c + ∫ p, B p ∂Q) - ψ r * c =
    c * (ψ t - ψ r) + (ψ t * (∫ q, B q ∂Q) - ∫ q, ψ q * B q ∂Q) + ∫ q, ψ q * B q ∂Q
  ring

end KPZ.Foundations

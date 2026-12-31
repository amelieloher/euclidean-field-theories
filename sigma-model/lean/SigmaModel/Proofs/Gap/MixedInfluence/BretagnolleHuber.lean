module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!
# The Bretagnolle–Huber inequality

A general lemma for `GapEntropyMatch` (P2:L5937–5944): two probability laws of relative entropy
at most `e` have total variation at most `1 - exp (-e) / 2`. With `r = dν/dμ`, Jensen gives
`exp (-e/2) ≤ ∫ √r dμ`, and on every event `(∫_B √r dμ)² ≤ μ B · ν B`.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapEntropyMatch

variable {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem integrable_sqrt_rnDeriv :
    Integrable (fun x => Real.sqrt (ν.rnDeriv μ x).toReal) μ := by
  refine Integrable.mono' ((Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).add
    (integrable_const 1)) (ν.measurable_rnDeriv μ).ennreal_toReal.sqrt.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h : 0 ≤ (ν.rnDeriv μ x).toReal := ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  nlinarith [Real.sq_sqrt h, sq_nonneg (Real.sqrt (ν.rnDeriv μ x).toReal - 1),
    Real.sqrt_nonneg (ν.rnDeriv μ x).toReal]

/-- The Cauchy–Schwarz bound for the integral of `√(dν/dμ)` over an event. -/
private theorem sq_setIntegral_sqrt_le (B : Set Y) :
    (∫ x in B, Real.sqrt (ν.rnDeriv μ x).toReal ∂μ) ^ 2 ≤ μ.real B * ν.real B := by
  set I := ∫ x in B, Real.sqrt (ν.rnDeriv μ x).toReal ∂μ with hI
  set R := ∫ x in B, (ν.rnDeriv μ x).toReal ∂μ with hR
  have hR' : R ≤ ν.real B := Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top ν B)
  have hs : IntegrableOn (fun x => Real.sqrt (ν.rnDeriv μ x).toReal) B μ :=
    (integrable_sqrt_rnDeriv μ ν).integrableOn
  have hr : IntegrableOn (fun x => (ν.rnDeriv μ x).toReal) B μ :=
    Measure.integrable_toReal_rnDeriv.integrableOn
  have hq : ∀ s : ℝ, 0 ≤ μ.real B * (s * s) + (-2 * I) * s + ν.real B := by
    intro s
    have h1 : (∫ x in B, (Real.sqrt (ν.rnDeriv μ x).toReal - s) ^ 2 ∂μ) =
        R - 2 * s * I + s ^ 2 * μ.real B := by
      have h2 : ∀ x, (Real.sqrt (ν.rnDeriv μ x).toReal - s) ^ 2 =
          (ν.rnDeriv μ x).toReal - 2 * s * Real.sqrt (ν.rnDeriv μ x).toReal + s ^ 2 := by
        intro x
        rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg]
        ring
      simp only [h2]
      have h3 : IntegrableOn (fun x => 2 * s * Real.sqrt (ν.rnDeriv μ x).toReal) B μ :=
        hs.const_mul _
      have h4 : IntegrableOn (fun x => (ν.rnDeriv μ x).toReal -
          2 * s * Real.sqrt (ν.rnDeriv μ x).toReal) B μ := hr.sub h3
      rw [integral_add h4 (integrable_const _), integral_sub hr h3, integral_const_mul,
        setIntegral_const, smul_eq_mul, ← hI, ← hR, mul_comm (μ.real B)]
    have h5 : 0 ≤ ∫ x in B, (Real.sqrt (ν.rnDeriv μ x).toReal - s) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    rw [h1] at h5
    nlinarith
  have h := discrim_le_zero hq
  unfold discrim at h
  nlinarith

/-- Jensen: the Hellinger affinity is at least `exp (-e/2)`. -/
private theorem exp_le_integral_sqrt {e : ℝ} (he : 0 ≤ e) (hkl : klDiv μ ν ≤ ENNReal.ofReal e) :
    Real.exp (-e / 2) ≤ ∫ x, Real.sqrt (ν.rnDeriv μ x).toReal ∂μ := by
  have htop : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp htop
  have hD : (∫ x, llr μ ν x ∂μ) ≤ e := by
    rw [← toReal_klDiv_of_measure_eq hac (by simp)]
    exact ENNReal.toReal_le_of_le_ofReal he hkl
  have hexp : (fun x => Real.exp (-(llr μ ν x) / 2)) =ᵐ[μ]
      fun x => Real.sqrt (ν.rnDeriv μ x).toReal := by
    filter_upwards [exp_neg_llr hac] with x hx
    rw [Real.exp_half, hx]
  have hlin : Integrable (fun x => -(llr μ ν x) / 2) μ := hint.neg.div_const 2
  have hj : Real.exp (∫ x, -(llr μ ν x) / 2 ∂μ) ≤ ∫ x, Real.exp (-(llr μ ν x) / 2) ∂μ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hlin
      ((integrable_sqrt_rnDeriv μ ν).congr hexp.symm)
  rw [integral_congr_ae hexp, integral_div, integral_neg] at hj
  refine le_trans (Real.exp_le_exp.mpr ?_) hj
  linarith

/-- The scalar step: `p, q` the probabilities of one event and `a, b` the two affinities. -/
private theorem abs_sub_le_of_affinity {p q a b x : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hap : a ^ 2 ≤ p * q)
    (hbp : b ^ 2 ≤ (1 - p) * (1 - q)) (hx1 : x ≤ 1) (hab : x ≤ (a + b) ^ 2) :
    |p - q| ≤ 1 - x / 2 := by
  have h1 : 0 ≤ p * (1 - p) := mul_nonneg hp (sub_nonneg.mpr hp1)
  have h2 : 0 ≤ q * (1 - q) := mul_nonneg hq (sub_nonneg.mpr hq1)
  have h3 : (2 * (a * b)) ^ 2 ≤ (p * (1 - p) + q * (1 - q)) ^ 2 := by
    have h4 : a ^ 2 * b ^ 2 ≤ (p * q) * ((1 - p) * (1 - q)) :=
      mul_le_mul hap hbp (sq_nonneg _) (mul_nonneg hp hq)
    nlinarith [sq_nonneg (p * (1 - p) - q * (1 - q))]
  have h5 : 2 * (a * b) ≤ p * (1 - p) + q * (1 - q) :=
    le_of_sq_le_sq h3 (add_nonneg h1 h2)
  have h6 : (p - q) ^ 2 ≤ 1 - x := by nlinarith
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  nlinarith [sq_nonneg x]

/-- **Bretagnolle–Huber.** Relative entropy at most `e` leaves a common mass `exp (-e) / 2`. -/
theorem tv_le_of_klDiv_le {e : ℝ} (he : 0 ≤ e) (hkl : klDiv μ ν ≤ ENNReal.ofReal e) :
    Bg.tv μ ν ≤ ENNReal.ofReal (1 - Real.exp (-e) / 2) := by
  have hx1 : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)
  have h0 : 0 ≤ 1 - Real.exp (-e) / 2 := by linarith
  refine (Bg.TotalVariationReal.proof.{_, 0} Y ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩ _ h0).1.mpr
    fun A hA => ?_
  change |μ.real A - ν.real A| ≤ _
  have hA1 := sq_setIntegral_sqrt_le μ ν A
  have hA2 := sq_setIntegral_sqrt_le μ ν Aᶜ
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hA2
  refine abs_sub_le_of_affinity measureReal_nonneg measureReal_le_one measureReal_nonneg
    measureReal_le_one hA1 hA2 hx1 ?_
  rw [integral_add_compl hA (integrable_sqrt_rnDeriv μ ν)]
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_integral_sqrt μ ν he hkl) 2
  rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-e / 2) = -e by push_cast; ring] at h

end SigmaModel.GapEntropyMatch

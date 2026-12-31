module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniqueness of the limiting score

Finite-coordinate Fourier tests suffice in the identity at paper line
2944. Extending the tests by truncation determines the signed measure
with density equal to the difference of two proposed scores.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem eq_zero_of_dual_tests {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {d : E → ℝ} (hd : Continuous d) (hi : Integrable d μ)
    (ht : ∀ L : StrongDual ℝ E, (∫ x, (d x : ℂ) * Complex.exp (L x * Complex.I) ∂μ) = 0) :
    d = 0 := by
  let p (x : E) := ENNReal.ofReal (d x)
  let n (x : E) := ENNReal.ofReal (-d x)
  have hp : Measurable p := hd.measurable.ennreal_ofReal
  have hn : Measurable n := hd.neg.measurable.ennreal_ofReal
  have hpInt : Integrable (fun x => max (d x) 0) μ := hi.pos_part
  have hnInt : Integrable (fun x => max (-d x) 0) μ := hi.neg.pos_part
  have : IsFiniteMeasure (μ.withDensity p) := by
    apply isFiniteMeasure_withDensity
    have H := (lintegral_ofReal_ne_top_iff_integrable hpInt.aestronglyMeasurable
      (ae_of_all _ fun x => le_max_right (d x) 0)).2 hpInt
    simpa only [p, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero] using H
  have : IsFiniteMeasure (μ.withDensity n) := by
    apply isFiniteMeasure_withDensity
    have H := (lintegral_ofReal_ne_top_iff_integrable hnInt.aestronglyMeasurable
      (ae_of_all _ fun x => le_max_right (-d x) 0)).2 hnInt
    simpa only [n, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero] using H
  have he : μ.withDensity p = μ.withDensity n := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_apply, charFunDual_apply,
      integral_withDensity_eq_integral_toReal_smul hp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hn (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    let e (x : E) := Complex.exp (L x * Complex.I)
    have hne (x : E) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hi₀ (f : E → ℝ) (hf : Integrable f μ) :
        Integrable (fun x => (f x : ℂ) * e x) μ := by
      refine hf.norm.mono' (hf.ofReal.aestronglyMeasurable.mul
        (by unfold e; fun_prop)) ?_
      exact ae_of_all _ fun x => by rw [norm_mul, hne, mul_one, Complex.norm_real]
    have hdiff (x : E) : (p x).toReal • e x - (n x).toReal • e x = (d x : ℂ) * e x := by
      rw [show (p x).toReal = max (d x) 0 from ENNReal.toReal_ofReal',
        show (n x).toReal = max (-d x) 0 from ENNReal.toReal_ofReal',
        Complex.real_smul, Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub]
      congr 2
      rcases le_total (d x) 0 with h | h
      · simp only [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      · simp only [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    change (∫ x, (p x).toReal • e x ∂μ) = ∫ x, (n x).toReal • e x ∂μ
    rw [← sub_eq_zero, ← integral_sub]
    · simp_rw [hdiff]
      exact ht L
    · simpa only [p, ENNReal.toReal_ofReal', Complex.real_smul] using hi₀ _ hpInt
    · simpa only [n, ENNReal.toReal_ofReal', Complex.real_smul] using hi₀ _ hnInt
  have hpNonneg : ∀ᵐ x ∂μ.withDensity p, 0 ≤ d x := by
    apply (ae_withDensity_iff hp).2
    exact ae_of_all _ fun x hx => le_of_not_gt (fun h => hx (ENNReal.ofReal_eq_zero.mpr h.le))
  have hnNonpos : ∀ᵐ x ∂μ.withDensity n, d x ≤ 0 := by
    apply (ae_withDensity_iff hn).2
    exact ae_of_all _ fun x hx => le_of_not_gt (fun h => hx (ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h.le)))
  rw [← he] at hnNonpos
  have hps : ∀ᵐ x ∂μ, p x ≠ 0 → d x ≤ 0 := (ae_withDensity_iff hp).1 hnNonpos
  rw [he] at hpNonneg
  have hns : ∀ᵐ x ∂μ, n x ≠ 0 → 0 ≤ d x := (ae_withDensity_iff hn).1 hpNonneg
  refine (Continuous.ae_eq_iff_eq μ hd (continuous_const (y := 0))).1 ?_
  filter_upwards [hps, hns] with x hx hy
  exact le_antisymm (le_of_not_gt fun h => h.not_ge (hx (ENNReal.ofReal_pos.mpr h).ne'))
    (le_of_not_gt fun h => h.not_ge (hy (ENNReal.ofReal_pos.mpr (neg_pos.mpr h)).ne'))

/-- Two continuous integrable scores on a weighted field space with a
full-support law agree if their finite-coordinate Fourier pairings agree. -/
public theorem criticalFlow_score_unique {ι : Type*} [Countable ι]
    [MeasurableSpace ((lp (fun _ : ι => ℝ) 1))] [BorelSpace ((lp (fun _ : ι => ℝ) 1))]
    [SecondCountableTopology ((lp (fun _ : ι => ℝ) 1))] {μ : Measure ((lp (fun _ : ι => ℝ) 1))}
    [μ.IsOpenPosMeasure] {f g : (lp (fun _ : ι => ℝ) 1) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (h : ∀ (s : Finset ι) (a : ι → ℝ),
      (∫ x : (lp (fun _ : ι => ℝ) 1), (f x : ℂ) * Complex.exp ((↑(∑ i ∈ s, a i * x i) : ℂ) * Complex.I) ∂μ) =
      ∫ x : (lp (fun _ : ι => ℝ) 1), (g x : ℂ) * Complex.exp ((↑(∑ i ∈ s, a i * x i) : ℂ) * Complex.I) ∂μ) :
    f = g := by
  classical
  let d (x : (lp (fun _ : ι => ℝ) 1)) := f x - g x
  have hd : Continuous d := hf.sub hg
  have hdi : Integrable d μ := hfi.sub hgi
  have hz : d = 0 := by
    refine eq_zero_of_dual_tests hd hdi fun L => ?_
    let a (i : ι) := L (lp.single 1 i 1)
    let e (s : Finset ι) (x : (lp (fun _ : ι => ℝ) 1)) :=
      Complex.exp ((↑(∑ i ∈ s, a i * x i) : ℂ) * Complex.I)
    have he (s : Finset ι) : Continuous (e s) := by
      apply Complex.continuous_exp.comp
      apply (Complex.continuous_ofReal.comp ?_).mul continuous_const
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (lp.evalCLM ℝ (fun _ : ι => ℝ) 1 i).continuous
    have hen (s : Finset ι) (x : (lp (fun _ : ι => ℝ) 1)) : ‖e s x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hInt (F : (lp (fun _ : ι => ℝ) 1) → ℝ) (hF : Integrable F μ) (s : Finset ι) :
        Integrable (fun x => (F x : ℂ) * e s x) μ := by
      apply hF.norm.mono' (hF.ofReal.aestronglyMeasurable.mul (he s).aestronglyMeasurable)
      exact ae_of_all _ fun x => by
        rw [Pi.mul_apply, norm_mul, hen, mul_one]
        exact (Complex.norm_real (F x)).le
    have hzero (s : Finset ι) : (∫ x, (d x : ℂ) * e s x ∂μ) = 0 := by
      simp only [d, Complex.ofReal_sub, sub_mul, integral_sub (hInt f hfi s) (hInt g hgi s)]
      exact sub_eq_zero.mpr (h s a)
    have hlim (x : (lp (fun _ : ι => ℝ) 1)) : Tendsto (fun s => e s x) atTop
        (𝓝 (Complex.exp (L x * Complex.I))) := by
      have hh := L.continuous.continuousAt.tendsto.comp
        (lp.hasSum_single (show (1 : ℝ≥0∞) ≠ ⊤ from ENNReal.one_ne_top) x)
      change Tendsto _ atTop _ at hh
      have hs (s : Finset ι) : L (∑ i ∈ s, lp.single 1 i (x i)) = ∑ i ∈ s, a i * x i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hsingle : (lp.single 1 i (x i) : (lp (fun _ : ι => ℝ) 1)) = x i • lp.single 1 i 1 := by
          rw [← lp.single_smul, smul_eq_mul, mul_one]
        rw [hsingle, map_smul, smul_eq_mul, mul_comm]
      have hsum : Tendsto (fun s : Finset ι => ∑ i ∈ s, a i * x i) atTop (𝓝 (L x)) := by
        simpa only [Function.comp_def, hs] using hh
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hsum).mul_const Complex.I)
    have hlim' := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun s x => (d x : ℂ) * e s x) (f := fun x => (d x : ℂ) * Complex.exp (L x * Complex.I))
      (fun x => ‖d x‖) (.of_forall fun s => (hInt d hdi s).aestronglyMeasurable)
      (.of_forall fun s => ae_of_all _ fun x => by rw [norm_mul, hen, mul_one, Complex.norm_real])
      hdi.norm (ae_of_all _ fun x => (hlim x).const_mul (d x : ℂ))
    simp_rw [hzero] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  funext x
  exact sub_eq_zero.mp (congrFun hz x)

end Phi44.Proofs

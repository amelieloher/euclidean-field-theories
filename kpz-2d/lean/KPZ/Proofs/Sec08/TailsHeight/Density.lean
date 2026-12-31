module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
import KPZ.Proofs.Sec08.TailsHeight.Distribution
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of the distribution functions under exponential smoothing

This computes the density used in Step 4 of the proof of Lemma 8.2 by differentiating
the survival formula. The survival integrand is uniformly Lipschitz and the
unsmoothed law charges no point.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.TailsHeight

private theorem lip_exp_truncated (y : ℝ) :
    LipschitzWith 1 (fun z : ℝ => min 1 (Real.exp (y - z))) := by
  have he : LipschitzOnWith 1 Real.exp (Iic 0) := by
    apply (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    intro z hz
    have hreal : ‖Real.exp z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr hz
    exact_mod_cast hreal
  have heq (z : ℝ) : min 1 (Real.exp (y - z)) = Real.exp (min 0 (y - z)) := by
    rw [Monotone.map_min Real.exp_monotone, Real.exp_zero]
  have hsub : LipschitzWith 1 (fun z : ℝ => y - z) := by
    intro x z
    simp only [edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul]
    rw [show y - x - (y - z) = -(x - z) by ring, abs_neg]
  simp_rw [heq]
  have hh : LipschitzOnWith (1 * 1) (Real.exp ∘ fun z => min 0 (y - z)) univ :=
    he.comp (hsub.const_min 0).lipschitzOnWith (fun z _ => min_le_left _ _)
  change LipschitzWith 1 (Real.exp ∘ fun z => min 0 (y - z))
  simpa only [one_mul, lipschitzOnWith_univ] using hh

private theorem deriv_exp_truncated (y z : ℝ) (hz : y ≠ z) :
    HasDerivAt (fun x => min 1 (Real.exp (y - x)))
      (-(if y < z then Real.exp (y - z) else 0)) z := by
  rcases lt_or_gt_of_ne hz with h | h
  · have he : ∀ᶠ x in 𝓝 z, min 1 (Real.exp (y - x)) = Real.exp (y - x) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact min_eq_right (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hx.le))
    simp only [ite_eq_left h]
    have hd := ((hasDerivAt_const z y).sub (hasDerivAt_id z)).exp
    exact (by simpa only [Pi.sub_apply, id_eq, zero_sub, one_mul, mul_neg_one] using hd :
      HasDerivAt (fun x => Real.exp (y - x)) (-Real.exp (y - z)) z).congr_of_eventuallyEq he
  · have he : ∀ᶠ x in 𝓝 z, min 1 (Real.exp (y - x)) = 1 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact min_eq_left (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hx.le))
    simp only [ite_eq_right h.not_gt, neg_zero]
    exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq he

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → ℝ} (hF : Measurable F)

/-- The density of the law of the sum of the first observation and the exponential coordinate. -/
@[expose] public noncomputable def smoothDensity (P : Measure Ω) (F : Ω → ℝ) (z : ℝ) : ℝ :=
  ∫ ω, if F ω < z then Real.exp (F ω - z) else 0 ∂P

include hF

private theorem survival_real_eq (z : ℝ) :
    ((P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2}).toReal =
      ∫ ω, min 1 (Real.exp (F ω - z)) ∂P := by
  rw [exp_smoothed_survival P hF]
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ => by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
  exact (integrable_const (1 : ℝ)).mono'
    (measurable_const.min ((hF.sub_const z).exp)).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (by positivity)).trans_le (min_le_left _ _))

/-- The exponentially smoothed survival function has derivative minus the density. -/
public theorem hasDerivAt_smoothed_survival (z : ℝ) (hatom : P {ω | F ω = z} = 0) :
    HasDerivAt (fun u => ((P.prod (expMeasure 1)) {p | u ≤ F p.1 + p.2}).toReal)
      (-smoothDensity P F z) z := by
  simp_rw [survival_real_eq hF]
  let f := fun u ω => min 1 (Real.exp (F ω - u))
  have hf (u : ℝ) : AEStronglyMeasurable (f u) P :=
    (measurable_const.min ((hF.sub_const u).exp)).aestronglyMeasurable
  have hfi : Integrable (f z) P := (integrable_const (1 : ℝ)).mono' (hf z)
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (by positivity : 0 ≤ f z ω)).trans_le (min_le_left _ _))
  have hfm : Measurable fun ω => -(if F ω < z then Real.exp (F ω - z) else 0) :=
    (((hF.sub_const z).exp).ite (measurableSet_lt hF measurable_const) measurable_const).neg
  have hne : ∀ᵐ ω ∂P, F ω ≠ z := ae_iff.mpr (by simpa using hatom)
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip (F := f)
    (s := univ) (bound := fun _ => 1) univ_mem (Eventually.of_forall hf) hfi
    hfm.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      have h1 : Real.nnabs 1 = 1 := by
        ext
        simp
      rw [h1]
      exact (lip_exp_truncated (F ω)).lipschitzOnWith)
    (integrable_const 1) (hne.mono fun ω hω => deriv_exp_truncated _ _ hω)).2
  simpa only [integral_neg, smoothDensity, f] using h

omit [IsProbabilityMeasure P] in
/-- Adding the independent exponential makes every singleton a null event. -/
public theorem exp_smoothed_no_atom (z : ℝ) :
    (P.prod (expMeasure 1)) {p | F p.1 + p.2 = z} = 0 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let : NullSingletonClass (expMeasure 1) := by
    change NullSingletonClass (volume.withDensity (exponentialPDF 1))
    infer_instance
  have hs : MeasurableSet {p : Ω × ℝ | F p.1 + p.2 = z} :=
    measurableSet_eq_fun ((hF.comp measurable_fst).add measurable_snd) measurable_const
  rw [Measure.prod_apply hs]
  have he (ω : Ω) : Prod.mk ω ⁻¹' {p | F p.1 + p.2 = z} = {z - F ω} := by
    ext u
    change F ω + u = z ↔ u = z - F ω
    rw [add_comm, eq_sub_iff_add_eq]
  simp only [he, measure_singleton, lintegral_zero]

/-- At every point where the unsmoothed law is atomless, the smoothed CDF has the stated derivative. -/
public theorem hasDerivAt_smoothed_cdf (z : ℝ) (hatom : P {ω | F ω = z} = 0) :
    HasDerivAt (fun u => ((P.prod (expMeasure 1)) {p | F p.1 + p.2 ≤ u}).toReal)
      (smoothDensity P F z) z := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Q := P.prod (expMeasure 1)
  have he (u : ℝ) : (Q {p | F p.1 + p.2 ≤ u}).toReal =
      1 - (Q {p | u ≤ F p.1 + p.2}).toReal := by
    have H : {p : Ω × ℝ | F p.1 + p.2 ≤ u} =ᵐ[Q] {p | ¬u ≤ F p.1 + p.2} := by
      have hne : ∀ᵐ p ∂Q, F p.1 + p.2 ≠ u := ae_iff.mpr (by simpa using exp_smoothed_no_atom hF u)
      exact hne.mono fun p hp => by
        apply propext
        change F p.1 + p.2 ≤ u ↔ ¬u ≤ F p.1 + p.2
        rw [not_le]
        exact ⟨fun h => h.lt_of_ne hp, le_of_lt⟩
    rw [measure_congr H]
    exact probReal_compl_eq_one_sub
      (measurableSet_le measurable_const ((hF.comp measurable_fst).add measurable_snd))
  change HasDerivAt (fun u => (Q {p | F p.1 + p.2 ≤ u}).toReal) _ _
  simp_rw [he]
  simpa only [sub_neg_eq_add, zero_add, neg_neg] using
    (hasDerivAt_smoothed_survival hF z hatom).const_sub 1

end

end KPZ.TailsHeight

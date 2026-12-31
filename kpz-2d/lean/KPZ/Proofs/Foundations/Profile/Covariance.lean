module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Noise

/-!
# Square integrability and covariance of path profiles

The space integral is the periodized autocorrelation. Fubini gives the covariance at
intersecting active times, as in Section 8.2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.Profile

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}

theorem continuous_periodized_rescale (hl : 0 < l) (hd : 0 < d) :
    Continuous (periodize l (rescale d η)) :=
  (contDiff_periodize hl (contDiff_rescale η d) (fun _ => rescale_vanishes η hd)).continuous

private theorem measurable_fun (hd : 0 < d) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    (X : Path) : Measurable (pathProfileFun η d v l I X) := by
  have hc : Continuous (fun p : ℝ × Plane => X p.1 - p.2) :=
    (X.continuous.comp continuous_fst).sub continuous_snd
  exact (measurable_const.mul ((measurable_const.indicator hI).comp measurable_fst)).mul
    (((continuous_periodized_rescale η hl hd).comp hc).measurable)

private theorem fun_sq (hv : 0 ≤ v) (I : Set ℝ) (X : Path) (r : ℝ) (y : Plane) :
    pathProfileFun η d v l I X (r, y) ^ 2 =
      I.indicator (fun _ => v) r * (periodize l (rescale d η) (X r - y)) ^ 2 := by
  by_cases hr : r ∈ I
  · simp only [pathProfileFun, indicator_of_mem hr, Pi.one_apply, mul_one, mul_pow, Real.sq_sqrt hv]
  · simp only [pathProfileFun, indicator_of_notMem hr, mul_zero, zero_mul, zero_pow (by decide :
      (2 : ℕ) ≠ 0)]

private theorem space_sq_integrable (hd : 0 < d) (hl : 0 < l) (a : Plane) :
    IntegrableOn (fun y => (periodize l (rescale d η) (a - y)) ^ 2) (cell l) := by
  simpa only [pow_two] using integrableOn_cell_prod hl (contDiff_rescale η d)
    (fun _ => rescale_vanishes η hd) a a

theorem memLp_fun (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I : Set ℝ} (hI : MeasurableSet I) (hm : volume I < ⊤) (X : Path) :
    MemLp (pathProfileFun η d v l I X) 2 (spaceTimeMeasure l) := by
  have hmeas := measurable_fun η hd hl hI X (v := v)
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
  rw [KPZ.spaceTimeMeasure_eq]
  apply (integrable_prod_iff ((hmeas.pow_const 2).aestronglyMeasurable)).2
  refine ⟨ae_of_all _ fun r => ?_, ?_⟩
  · simp_rw [fun_sq η hv]
    exact (space_sq_integrable η hd hl (X r)).const_mul _
  · have heq (r : ℝ) :
        (∫ y in cell l, ‖pathProfileFun η d v l I X (r, y) ^ 2‖) =
          I.indicator (fun _ => periodize l (pairPotential η d v) 0) r := by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), fun_sq η hv, integral_const_mul]
      by_cases hr : r ∈ I
      · simp only [indicator_of_mem hr]
        rw [mul_comm v]
        simpa only [sub_self, pow_two] using integral_cell_rescale η hd hl v (X r) (X r)
      · simp only [indicator_of_notMem hr, zero_mul]
    simp_rw [heq]
    exact (integrable_indicator_iff hI).2 (integrableOn_const hm.ne)

theorem ae_profile_eq (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I : Set ℝ} (hI : MeasurableSet I) (hm : volume I < ⊤) (X : Path) :
    ⇑(pathProfile η d v l I X) =ᵐ[spaceTimeMeasure l] pathProfileFun η d v l I X := by
  unfold pathProfile
  rw [dite_eq_left (memLp_fun η hd hv hl hI hm X)]
  exact (memLp_fun η hd hv hl hI hm X).coeFn_toLp

private theorem fun_mul (hv : 0 ≤ v) (I J : Set ℝ) (X Y : Path) (r : ℝ) (y : Plane) :
    pathProfileFun η d v l I X (r, y) * pathProfileFun η d v l J Y (r, y) =
      (I ∩ J).indicator (fun _ => v) r *
        (periodize l (rescale d η) (X r - y) * periodize l (rescale d η) (Y r - y)) := by
  by_cases hi : r ∈ I <;> by_cases hj : r ∈ J
  all_goals
    simp only [pathProfileFun, mem_inter_iff, hi, hj, true_and, false_and,
      indicator_of_mem, indicator_of_notMem, not_false_eq_true, Pi.one_apply, mul_one,
      mul_zero, zero_mul]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hv]

theorem inner_profile (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I J : Set ℝ} (hi : MeasurableSet I) (him : volume I < ⊤)
    (hj : MeasurableSet J) (hjm : volume J < ⊤) (X Y : Path) :
    ⟪pathProfile η d v l I X, pathProfile η d v l J Y⟫_ℝ =
      ∫ r in I ∩ J, periodize l (pairPotential η d v) (X r - Y r) := by
  have he : (fun p => ⟪pathProfile η d v l I X p, pathProfile η d v l J Y p⟫_ℝ) =ᵐ[spaceTimeMeasure l]
      fun p => pathProfileFun η d v l I X p * pathProfileFun η d v l J Y p := by
    filter_upwards [ae_profile_eq η hd hv hl hi him X, ae_profile_eq η hd hv hl hj hjm Y]
      with p hp hq
    rw [hp, hq, real_inner_comm]
    rfl
  have hint : Integrable (fun p => pathProfileFun η d v l I X p * pathProfileFun η d v l J Y p)
      (spaceTimeMeasure l) :=
    (L2.integrable_inner (pathProfile η d v l I X) (pathProfile η d v l J Y)).congr he
  rw [L2.inner_def, integral_congr_ae he, KPZ.spaceTimeMeasure_eq] at ⊢
  rw [KPZ.spaceTimeMeasure_eq] at hint
  rw [integral_prod _ hint, ← integral_indicator (hi.inter hj)]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  simp_rw [fun_mul η hv, integral_const_mul]
  by_cases hr : r ∈ I ∩ J
  · simp only [indicator_of_mem hr]
    rw [mul_comm v, integral_cell_rescale η hd hl]
  · simp only [indicator_of_notMem hr, zero_mul]

theorem profile_union (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I J : Set ℝ} (hi : MeasurableSet I) (him : volume I < ⊤)
    (hj : MeasurableSet J) (hjm : volume J < ⊤) (hij : Disjoint I J) (X : Path) :
    pathProfile η d v l (I ∪ J) X = pathProfile η d v l I X + pathProfile η d v l J X := by
  have hm : volume (I ∪ J) < ⊤ :=
    (measure_union_le I J).trans_lt (ENNReal.add_lt_top.2 ⟨him, hjm⟩)
  apply Lp.ext
  filter_upwards [ae_profile_eq η hd hv hl (hi.union hj) hm X,
    ae_profile_eq η hd hv hl hi him X, ae_profile_eq η hd hv hl hj hjm X,
    Lp.coeFn_add (pathProfile η d v l I X) (pathProfile η d v l J X)] with p hu hpi hpj ha
  rw [hu, ha, Pi.add_apply, hpi, hpj]
  have he : (I ∪ J).indicator (1 : ℝ → ℝ) p.1 =
      I.indicator (1 : ℝ → ℝ) p.1 + J.indicator (1 : ℝ → ℝ) p.1 :=
    congrFun (indicator_union_of_disjoint hij (1 : ℝ → ℝ)) p.1
  simp only [pathProfileFun, he, mul_add, add_mul]

end KPZ.Foundations.Profile

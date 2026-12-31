module

public import Phi44.Proofs.S1314.Generator.BoxFlow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Spatial derivative bound for the truncated box average at lines 4493 and 4499. -/

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal BoundedContinuousFunction Topology

namespace Phi44.Proofs.Generator

variable {S : Finset Site} {n : ℕ}

private def observed (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (u : BoxE S) (w : C(ℝ≥0, BoxE S)) (t : ℝ) : Fin n → ℝ :=
  fun i => boxPath S m g hg u w t (sites i)

/-- The expectation of a bounded cylinder along the box flow with a given forcing law. -/
public def boxAverage (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) (f : (Fin n → ℝ) →ᵇ ℝ) (u : BoxE S) (t : ℝ) : ℝ :=
  ∫ w, f (observed m g hg sites u w t) ∂ν

private theorem average_integrable (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) (u : BoxE S) (t : ℝ) :
    Integrable (fun w : PathSpace (BoxE S) => f (observed m g hg sites u w t)) ν := by
  have hc : Continuous (fun w : PathSpace (BoxE S) => f (observed m g hg sites u w t)) :=
    f.continuous.comp (continuous_pi fun i =>
      box_path_continuous_driver S m g hg u t (sites i))
  exact (integrable_const ‖f‖).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

private theorem average_continuous_time (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) (u : BoxE S) :
    Continuous (boxAverage m g hg sites ν f u) := by
  apply continuous_iff_continuousAt.2
  intro t
  unfold boxAverage
  apply continuousAt_of_dominated (bound := fun _ => ‖f‖)
  · exact Eventually.of_forall fun s => (average_integrable m g hg sites ν f u s).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact Eventually.of_forall fun w =>
      (f.continuous.comp (continuous_pi fun i =>
        (box_path_spec S m g hg u w).1 (sites i))).continuousAt

private theorem average_continuous_initial (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) (t : ℝ) :
    Continuous (fun u => boxAverage m g hg sites ν f u t) := by
  apply continuous_iff_continuousAt.2
  intro u
  unfold boxAverage
  apply continuousAt_of_dominated (bound := fun _ => ‖f‖)
  · exact Eventually.of_forall fun z => (average_integrable m g hg sites ν f z t).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact Eventually.of_forall fun w =>
      (f.continuous.comp (continuous_pi fun i =>
        box_path_continuous_initial S m g hg w t (sites i))).continuousAt

private theorem average_norm_le (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) (u : BoxE S) (t : ℝ) :
    ‖boxAverage m g hg sites ν f u t‖ ≤ ‖f‖ := by
  unfold boxAverage
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := ν) (f := fun w => f (observed m g hg sites u w t))
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

/-- The exponentially discounted box average up to (T), as in line 4493. -/
public def boxTruncated (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) (f : (Fin n → ℝ) →ᵇ ℝ) (u : BoxE S) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-t) * boxAverage m g hg sites ν f u t

private theorem truncated_integrable (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) (u : BoxE S) (T : ℝ) :
    IntervalIntegrable (fun t => Real.exp (-t) * boxAverage m g hg sites ν f u t) volume 0 T :=
  ((Real.continuous_exp.comp continuous_neg).mul
    (average_continuous_time m g hg sites ν f u)).intervalIntegrable _ _

/-- The time-integrated expectation is continuous in the box initial configuration. -/
public theorem box_truncated_continuous (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) (T : ℝ) :
    Continuous (fun u => boxTruncated m g hg sites ν f u T) := by
  apply continuous_iff_continuousAt.2
  intro u
  unfold boxTruncated
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun t => Real.exp (-t) * ‖f‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun z =>
      ((Real.continuous_exp.comp continuous_neg).mul
        (average_continuous_time m g hg sites ν f z)).aestronglyMeasurable
  · exact Eventually.of_forall fun z => Eventually.of_forall fun t _ => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (average_norm_le m g hg sites ν f z t) (Real.exp_nonneg _)
  · exact ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable _ _
  · exact Eventually.of_forall fun t _ =>
      ((average_continuous_initial m g hg sites ν f t).const_mul (Real.exp (-t))).continuousAt

private theorem tail_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ expTail t n := by
  apply tsum_nonneg
  intro i
  split_ifs <;> positivity

private theorem tail_mono {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) {ρ k : ℕ} (hρ : ρ ≤ k) :
    expTail t k ≤ expTail T ρ := by
  have hs (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
      Summable (fun i : ℕ => if j ≤ i then (8 * r) ^ i / (i.factorial : ℝ) else 0) := by
    refine (Real.summable_pow_div_factorial (8 * r)).of_nonneg_of_le ?_ ?_
    · intro i
      split_ifs <;> positivity
    · intro i
      split_ifs
      · exact le_rfl
      · positivity
  exact (hs t ht k).tsum_le_tsum (fun i => by
    by_cases hi : k ≤ i
    · rw [ite_eq_left hi, ite_eq_left (hρ.trans hi)]
      gcongr
    · rw [ite_eq_right hi]
      have h := ht.trans hT
      split_ifs <;> positivity) (hs T (ht.trans hT) ρ)

private theorem observed_dist_le (hwalk : WalkBounds.Stmt)
    {m g : ℝ} (hg : 0 ≤ g) (sites : Fin n → S) (u : BoxE S) (y : S)
    {ρ : ℕ} (hρ : ∀ i, ρ ≤ siteDistOne (sites i) y)
    (a b : ℝ) (w : C(ℝ≥0, BoxE S)) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    dist (observed m g hg sites (u + a • EuclideanSpace.basisFun S ℝ y) w t)
        (observed m g hg sites (u + b • EuclideanSpace.basisFun S ℝ y) w t) ≤
      Real.exp (|m| * T) * expTail T ρ * |a - b| := by
  refine (dist_pi_le_iff (mul_nonneg
    (mul_nonneg (Real.exp_nonneg _) (tail_nonneg (ht.1.trans ht.2) ρ)) (abs_nonneg _))).2 fun i => ?_
  have h := (box_path_coordinate_lipschitz hwalk S m g hg u w (sites i) y ht.1).dist_le_mul a b
  let k := siteDistOne (sites i) y
  let c := Real.exp (|m| * T) * expTail T ρ
  have hpos : 0 ≤ expTail T ρ := tail_nonneg (ht.1.trans ht.2) ρ
  have he : Real.exp (|m| * t) * expTail t k ≤ c := by
    unfold c
    have hpos' : 0 ≤ expTail t k := tail_nonneg ht.1 k
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
      (tail_mono ht.1 ht.2 (hρ i)) hpos' (Real.exp_nonneg _)
  have hc : 0 ≤ c := mul_nonneg (Real.exp_nonneg _) hpos
  have hcoeff : ((Real.exp (|m| * t) * expTail t k).toNNReal : ℝ) ≤ c := by
    rw [Real.coe_toNNReal']
    exact max_le he hc
  change dist (boxPath S m g hg _ w t (sites i)) (boxPath S m g hg _ w t (sites i)) ≤ c * |a - b|
  exact h.trans (by rw [Real.dist_eq]; exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))

/-- The truncated box expectation has the uniform single-spin derivative bound used for the
boundary term. -/
public theorem box_truncated_partial_bound (hwalk : WalkBounds.Stmt)
    {m g : ℝ} (hg : 0 ≤ g) (sites : Fin n → S) (u : BoxE S) (y : S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    {ρ : ℕ} (hρ : ∀ i, ρ ≤ siteDistOne (sites i) y) {T : ℝ} (hT : 0 ≤ T) :
    ‖deriv (fun a : ℝ => boxTruncated m g hg sites ν f
      (u + a • EuclideanSpace.basisFun S ℝ y) T) 0‖ ≤
      (L : ℝ) * Real.exp (|m| * T) * T * expTail T ρ := by
  let u' (a : ℝ) := u + a • EuclideanSpace.basisFun S ℝ y
  let c := (L : ℝ) * Real.exp (|m| * T) * expTail T ρ
  have hpos : 0 ≤ expTail T ρ := tail_nonneg hT ρ
  have hc : 0 ≤ c := by unfold c; positivity
  let F (a : ℝ) := boxTruncated m g hg sites ν f (u' a) T
  have hLip : LipschitzWith (c * T).toNNReal F := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) :
        ‖boxAverage m g hg sites ν f (u' a) t - boxAverage m g hg sites ν f (u' b) t‖ ≤
          c * |a - b| := by
      unfold boxAverage
      rw [← integral_sub (average_integrable m g hg sites ν f (u' a) t)
        (average_integrable m g hg sites ν f (u' b) t)]
      have h := norm_integral_le_of_norm_le_const (μ := ν) (C := c * |a - b|)
        (f := fun w => f (observed m g hg sites (u' a) w t) -
          f (observed m g hg sites (u' b) w t))
      refine (h (Eventually.of_forall fun w => ?_)).trans_eq (by simp [measureReal_def])
      apply (hf.norm_sub_le _ _).trans
      have hdist := observed_dist_le hwalk (m := m) hg sites u y hρ a b w ht
      refine (mul_le_mul_of_nonneg_left hdist L.coe_nonneg).trans_eq ?_
      unfold c
      ring
    rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hc hT), ← Real.norm_eq_abs]
    unfold F boxTruncated
    rw [← intervalIntegral.integral_sub (truncated_integrable m g hg sites ν f (u' a) T)
      (truncated_integrable m g hg sites ν f (u' b) T)]
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := c * |a - b|)
      (f := fun t => Real.exp (-t) * boxAverage m g hg sites ν f (u' a) t -
        Real.exp (-t) * boxAverage m g hg sites ν f (u' b) t) (fun t ht => ?_)
    · rwa [abs_of_nonneg (sub_nonneg.mpr hT), sub_zero, mul_right_comm] at he
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))).trans ?_
      · exact le_trans (min_eq_left hT).ge ht.1.le
      · exact hpoint t ⟨le_trans (min_eq_left hT).ge ht.1.le, ht.2.trans (max_eq_right hT).le⟩
  have H := (norm_deriv_le_of_lipschitz hLip (x₀ := 0)).trans_eq
    (Real.coe_toNNReal _ (mul_nonneg hc hT))
  exact H.trans_eq (by unfold c; ring)

/-- The box approximation viewed as a function of the full initial field. -/
@[expose] public def boxTest (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) (f : (Fin n → ℝ) →ᵇ ℝ) (T : ℝ) (φ : Field) : ℝ :=
  boxTruncated m g hg sites ν f (WithLp.toLp 2 (restrictTo S φ)) T

private theorem update_restrict (φ : Field) (y : S) (a : ℝ) :
    (WithLp.toLp 2 (restrictTo S (Function.update φ y (φ y + a))) : BoxE S) =
      WithLp.toLp 2 (restrictTo S φ) + a • EuclideanSpace.basisFun S ℝ y := by
  ext x
  by_cases hx : x = y
  · subst x
    simp [restrictTo, EuclideanSpace.basisFun_apply]
  · have hx' : x.val ≠ y.val := fun h => hx (Subtype.ext h)
    simp [restrictTo, EuclideanSpace.basisFun_apply, hx, hx']

private theorem measurable_directional (F : BoxE S → ℝ) (hF : Continuous F)
    (v : BoxE S) : Measurable (fun u => deriv (fun a : ℝ => F (u + a • v)) 0) := by
  let k (u : BoxE S) (a : ℝ) := F (u + a • v)
  have hc : Continuous k.uncurry :=
    hF.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hh : Measurable (fun p : BoxE S × ℝ => deriv (k p.1) p.2) :=
    measurable_deriv_with_param (f := k) hc
  exact hh.comp (measurable_id.prodMk measurable_const)

/-- Measurability of the spin derivative of the box test. -/
public theorem box_test_partial_measurable (m g : ℝ) (hg : 0 ≤ g) (sites : Fin n → S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) (T : ℝ) (y : S) :
    Measurable (spinPartial (boxTest m g hg sites ν f T) y) := by
  have hQ : Measurable (fun φ => (WithLp.toLp 2 (restrictTo S φ) : BoxE S)) :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun x => continuous_apply x.val)).measurable
  have hc := box_truncated_continuous m g hg sites ν f T
  have hd := measurable_directional _ hc (EuclideanSpace.basisFun S ℝ y)
  have he : spinPartial (boxTest m g hg sites ν f T) y = fun φ =>
      deriv (fun a : ℝ => boxTruncated m g hg sites ν f
        (WithLp.toLp 2 (restrictTo S φ) + a • EuclideanSpace.basisFun S ℝ y) T) 0 := by
    funext φ
    unfold spinPartial boxTest
    simp only [update_restrict]
  rw [he]
  exact hd.comp hQ

/-- The boundary derivative bound for the box test as a function of the full field. -/
public theorem box_test_partial_bound (hwalk : WalkBounds.Stmt)
    {m g : ℝ} (hg : 0 ≤ g) (sites : Fin n → S) (y : S)
    (ν : Measure (PathSpace (BoxE S))) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    {ρ : ℕ} (hρ : ∀ i, ρ ≤ siteDistOne (sites i) y) {T : ℝ} (hT : 0 ≤ T) (φ : Field) :
    ‖spinPartial (boxTest m g hg sites ν f T) y φ‖ ≤
      (L : ℝ) * Real.exp (|m| * T) * T * expTail T ρ := by
  unfold spinPartial boxTest
  simp only [update_restrict]
  exact box_truncated_partial_bound hwalk hg sites (WithLp.toLp 2 (restrictTo S φ)) y ν f hf hρ hT

end Phi44.Proofs.Generator

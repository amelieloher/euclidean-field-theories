module

public import Phi44.Statements.S12.ChainRule
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The classical forward gradient identity (e.lift), paper lines 3838–3846. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem gaussianExpSup {J : Type*} [Fintype J] [DecidableEq J]
    (μ : Measure (EuclideanSpace ℝ J)) [IsGaussian μ] {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun z => Real.exp (a * ‖(WithLp.ofLp z : J → ℝ)‖)) μ := by
  let L (j : J) : EuclideanSpace ℝ J →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : J => ℝ) j)
  have hL (j : J) (t : ℝ) : Integrable (fun z => Real.exp (t * L j z)) μ := by
    change Integrable ((fun x : ℝ => Real.exp (t * x)) ∘ L j) μ
    rw [← integrable_map_measure (g := fun x : ℝ => Real.exp (t * x))
      (by fun_prop) (L j).continuous.measurable.aemeasurable, IsGaussian.map_eq_gaussianReal]
    exact integrable_exp_mul_gaussianReal t
  let B (z : EuclideanSpace ℝ J) := 1 + ∑ j, (Real.exp (a * L j z) + Real.exp (-a * L j z))
  have hB : Integrable B μ := (integrable_const _).add
    (integrable_finsetSum Finset.univ fun j _ => (hL j a).add (hL j (-a)))
  refine hB.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hOne : 1 ≤ B z := le_add_of_nonneg_right (by positivity)
  have hj (j : J) : Real.exp (a * ‖(WithLp.ofLp z : J → ℝ) j‖) ≤ B z := by
    change Real.exp (a * |L j z|) ≤ _
    have hs : Real.exp (a * L j z) + Real.exp (-a * L j z) ≤ B z :=
      (Finset.single_le_sum (f := fun i => Real.exp (a * L i z) + Real.exp (-a * L i z))
        (fun _ _ => by positivity) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
    by_cases hz : 0 ≤ L j z
    · rw [abs_of_nonneg hz]
      exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans hs
    · rw [abs_of_neg (lt_of_not_ge hz), mul_neg, ← neg_mul]
      exact (le_add_of_nonneg_left (Real.exp_pos _).le).trans hs
  by_cases haz : a = 0
  · simpa only [haz, zero_mul, Real.exp_zero] using hOne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  have hlog : 0 ≤ Real.log (B z) := Real.log_nonneg hOne
  have hnorm : ‖(WithLp.ofLp z : J → ℝ)‖ ≤ Real.log (B z) / a := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hlog ha)).2
    intro j
    apply (le_div_iff₀ ha').2
    rw [mul_comm]
    apply Real.exp_le_exp.mp
    simpa only [Real.exp_log (zero_lt_one.trans_le hOne)] using hj j
  rw [← Real.exp_log (zero_lt_one.trans_le hOne), Real.exp_le_exp]
  exact (le_div_iff₀' ha').mp hnorm

private theorem expValueBound {J : Type*} [Fintype J] {f : (J → ℝ) → ℂ}
    (hf : Differentiable ℝ f) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hg : ∀ w, ‖fderiv ℝ f w‖ ≤ K * Real.exp (a * ‖w‖)) (w : J → ℝ) :
    ‖f w‖ ≤ (‖f 0‖ + K) * Real.exp ((a + 1) * ‖w‖) := by
  have hder : ∀ u ∈ Metric.closedBall (0 : J → ℝ) ‖w‖,
      ‖fderiv ℝ f u‖ ≤ K * Real.exp (a * ‖w‖) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact (hg u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu ha)) hK)
  have hb := (convex_closedBall (0 : J → ℝ) ‖w‖).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hf u) hder (Metric.mem_closedBall_self (norm_nonneg w))
    (by rw [Metric.mem_closedBall, dist_zero_right])
  rw [sub_zero] at hb
  have hn : ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
  calc
    ‖f w‖ ≤ ‖f w - f 0‖ + ‖f 0‖ := by simpa only [sub_add_cancel] using norm_add_le (f w - f 0) (f 0)
    _ ≤ (K * Real.exp (a * ‖w‖)) * Real.exp ‖w‖ + ‖f 0‖ :=
      add_le_add (hb.trans (mul_le_mul_of_nonneg_left hn (by positivity))) le_rfl
    _ ≤ (‖f 0‖ + K) * Real.exp ((a + 1) * ‖w‖) := by
      rw [show (a + 1) * ‖w‖ = a * ‖w‖ + ‖w‖ by ring, Real.exp_add, add_mul]
      have h := le_mul_of_one_le_right (norm_nonneg (f 0))
        (Real.one_le_exp (by positivity : 0 ≤ a * ‖w‖ + ‖w‖))
      rw [Real.exp_add] at h
      rw [mul_assoc, add_comm]
      exact add_le_add h le_rfl

private theorem affineGaussianDerivative {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : (I → ℝ) →L[ℝ] (J → ℝ)) (μ : Measure (EuclideanSpace ℝ J)) [IsGaussian μ]
    {f : (J → ℝ) → ℂ} (hf : HasExpGradientC f) (p : I → ℝ) :
    let D (z : EuclideanSpace ℝ J) := fderiv ℝ f (A p + WithLp.ofLp z)
    HasFDerivAt (fun q => ∫ z, f (A q + WithLp.ofLp z) ∂μ)
      (∫ z, (D z).comp A ∂μ) p ∧ Integrable D μ := by
  dsimp only
  obtain ⟨hc, K₀, a₀, hg₀⟩ := hf
  let K := max 0 K₀
  let a := max 0 a₀
  have hK : 0 ≤ K := le_max_left _ _
  have ha : 0 ≤ a := le_max_left _ _
  have hg (w : J → ℝ) : ‖fderiv ℝ f w‖ ≤ K * Real.exp (a * ‖w‖) := by
    refine (hg₀ w).trans ?_
    exact mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
      (Real.exp_pos _).le hK
  have hd := hc.differentiable (by simp)
  have hc' := hc.continuous_fderiv (by simp)
  let W (q : I → ℝ) (z : EuclideanSpace ℝ J) := A q + WithLp.ofLp z
  let D (q : I → ℝ) (z : EuclideanSpace ℝ J) := fderiv ℝ f (W q z)
  have hW (q : I → ℝ) : Continuous (W q) :=
    continuous_const.add (PiLp.continuous_ofLp _ _)
  have hD (q : I → ℝ) : Continuous (D q) := hc'.comp (hW q)
  let R := ‖A‖ * (‖p‖ + 1)
  have hR (q : I → ℝ) (hq : q ∈ Metric.ball p 1) (z : EuclideanSpace ℝ J) :
      ‖W q z‖ ≤ R + ‖(WithLp.ofLp z : J → ℝ)‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hq' := norm_add_le (q - p) p
    rw [sub_add_cancel] at hq'
    have hqR : ‖q‖ ≤ ‖p‖ + 1 := by linarith only [hq, hq']
    exact (norm_add_le _ _).trans (add_le_add
      ((A.le_opNorm q).trans (mul_le_mul_of_nonneg_left hqR (norm_nonneg _))) le_rfl)
  have he (t : ℝ) (ht : 0 ≤ t) (q : I → ℝ) (hq : q ∈ Metric.ball p 1)
      (z : EuclideanSpace ℝ J) :
      Real.exp (t * ‖W q z‖) ≤ Real.exp (t * R) * Real.exp (t * ‖(WithLp.ofLp z : J → ℝ)‖) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR q hq z) ht)
  let hp : p ∈ Metric.ball p 1 := Metric.mem_ball_self zero_lt_one
  have hfint : Integrable (fun z => f (W p z)) μ := by
    refine ((gaussianExpSup μ (show 0 ≤ a + 1 by positivity)).const_mul
      ((‖f 0‖ + K) * Real.exp ((a + 1) * R))).mono'
      (hc.continuous.comp (hW p)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [mul_assoc]
    exact (expValueBound hd hK ha hg _).trans (mul_le_mul_of_nonneg_left
      (he (a + 1) (by positivity) p hp z) (by positivity))
  have hbound (q : I → ℝ) (hq : q ∈ Metric.ball p 1) (z : EuclideanSpace ℝ J) :
      ‖D q z‖ ≤ (K * Real.exp (a * R)) * Real.exp (a * ‖(WithLp.ofLp z : J → ℝ)‖) := by
    rw [mul_assoc]
    exact (hg _).trans (mul_le_mul_of_nonneg_left (he a ha q hq z) hK)
  have hDint : Integrable (D p) μ :=
    ((gaussianExpSup μ ha).const_mul (K * Real.exp (a * R))).mono'
      (hD p).aestronglyMeasurable (ae_of_all _ (hbound p hp))
  have hcomp (q : I → ℝ) : Continuous (fun z => (D q z).comp A) :=
    ((ContinuousLinearMap.compL ℝ (I → ℝ) (J → ℝ) ℂ).flip A).continuous.comp (hD q)
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun q z => (D q z).comp A) (Metric.ball_mem_nhds p zero_lt_one)
    (Eventually.of_forall fun q => (hc.continuous.comp (hW q)).aestronglyMeasurable)
    hfint (hcomp p).aestronglyMeasurable (ae_of_all _ fun z q hq => ?_)
    ((gaussianExpSup μ ha).const_mul (‖A‖ * (K * Real.exp (a * R))))
    (ae_of_all _ fun z q _ => (hd (W q z)).hasFDerivAt.comp q
      (A.hasFDerivAt.add_const _)), hDint⟩
  rw [mul_assoc, mul_comm ‖A‖]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hbound q hq z) (norm_nonneg A))

public theorem liftGradient_of (h : Phi44.LiftLaw.Stmt) : Phi44.LiftGradient.Stmt := by
  classical
  intro C e d hd f hf
  obtain ⟨S, _, _, hS⟩ := h C e d hd
  let A := (C.meanMap e d hd).mulVecLin.toContinuousLinearMap
  let μ := multivariateGaussian 0 S
  have hExp {g : TorusField (C.extSide (e + d)) → ℂ} (hg : Continuous g) (p) :
      C.condExpDown e d hd g p = ∫ z, g (A p + WithLp.ofLp z) ∂μ := by
    unfold ObservationChain.condExpDown
    rw [hS]
    exact integral_map ((continuous_const (y := A p)).add (PiLp.continuous_ofLp _ _)).aemeasurable
      hg.aestronglyMeasurable
  have hEq := funext (hExp hf.1.continuous)
  have hDer p := affineGaussianDerivative A μ hf p
  refine ⟨fun p => hEq ▸ (hDer p).1.differentiableAt, fun p x => ?_⟩
  let D (z : EuclideanSpace ℝ (TorusSite (C.extSide (e + d)))) :=
    fderiv ℝ f (A p + WithLp.ofLp z)
  let u : TorusField (C.extSide e) := Pi.single x 1
  have hcol : A u = ∑ y, C.meanMap e d hd y x • (Pi.single y 1 :
      TorusField (C.extSide (e + d))) := by
    ext y
    change ((C.meanMap e d hd) *ᵥ u) y = _
    rw [Matrix.mulVec_single_one]
    simp [Pi.single_apply, Finset.sum_apply, Matrix.col_apply]
  have hEval y : Integrable (fun z => D z (Pi.single y 1)) μ :=
    (ContinuousLinearMap.apply ℝ ℂ _).integrable_comp (hDer p).2
  have hint : Integrable (fun z => (D z).comp A) μ :=
    ((ContinuousLinearMap.compL ℝ (TorusField (C.extSide e))
      (TorusField (C.extSide (e + d))) ℂ).flip A).integrable_comp (hDer p).2
  have hPart y : C.condExpDown e d hd (partialAt f y) p = ∫ z, D z (Pi.single y 1) ∂μ :=
    hExp ((ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
      (hf.1.continuous_fderiv (by simp))) p
  simp_rw [hPart]
  rw [partialAt, hEq, (hDer p).1.fderiv, ContinuousLinearMap.integral_apply hint]
  change _ * (∫ z, D z (A u) ∂μ) = _
  rw [hcol]
  simp_rw [map_sum, map_smul]
  let F (y : TorusSite (C.extSide (e + d))) (z : EuclideanSpace ℝ (TorusSite (C.extSide (e + d)))) :=
    C.meanMap e d hd y x • D z (Pi.single y 1)
  have hsum : (∫ z, ∑ y, F y z ∂μ) = ∑ y, ∫ z, F y z ∂μ :=
    integral_finsetSum _ fun y _ => (hEval y).smul (C.meanMap e d hd y x)
  change _ * (∫ z, ∑ y, F y z ∂μ) = _
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [F, integral_smul]
  change _ * ((C.meanMap e d hd y x : ℂ) * _) = _
  simp only [ObservationChain.blockSum, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

end Phi44.Proofs

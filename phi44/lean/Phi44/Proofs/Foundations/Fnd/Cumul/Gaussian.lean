module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.Fnd.Cumul.Laplace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Gaussian coordinate cumulants, as used in the degree count at paper line 1465. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace Phi44.Proofs

private noncomputable def evalSum {J : Type*} [Fintype J] (d : J → ℝ) :
    (J → ℝ) →L[ℝ] ℝ := ∑ j, d j • ContinuousLinearMap.proj j

private theorem evalSum_apply {J : Type*} [Fintype J] (d x : J → ℝ) :
    evalSum d x = ∑ j, d j * x j := by
  simp only [evalSum, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

private theorem integrable_exp_evalSum {J : Type*} [Fintype J]
    (ν : Measure (J → ℝ)) [IsGaussian ν] (d : J → ℝ) :
    Integrable (fun x => Real.exp (∑ j, d j * x j)) ν := by
  have hh := IsGaussian.map_eq_gaussianReal (μ := ν) (evalSum d)
  have he : Integrable Real.exp (ν.map (evalSum d)) := by
    rw [hh]
    simpa only [one_mul] using integrable_exp_mul_gaussianReal 1
  have hi := (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
    (evalSum d).continuous.aemeasurable).mp he
  change Integrable (fun x => Real.exp (evalSum d x)) ν at hi
  simpa only [evalSum_apply] using hi

private theorem integrable_exp_sum_abs {J : Type*} [Fintype J]
    (ν : Measure (J → ℝ)) [IsGaussian ν] (a : ℝ) :
    Integrable (fun x => Real.exp (a * ∑ j, |x j|)) ν := by
  classical
  let w (e : J → Bool) (x : J → ℝ) := Real.exp (∑ j, (if e j then a else -a) * x j)
  have hi (e : J → Bool) : Integrable (w e) ν := integrable_exp_evalSum ν _
  have hm : Measurable (fun x : J → ℝ => Real.exp (a * ∑ j, |x j|)) := by fun_prop
  refine (integrable_finsetSum univ (fun e _ => hi e)).mono' hm.aestronglyMeasurable
    (.of_forall fun x => ?_)
  let e (j : J) : Bool := decide (0 ≤ x j)
  have hterm : Real.exp (a * ∑ j, |x j|) = w e x := by
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases h : 0 ≤ x j
    · simp [e, h, abs_of_nonneg h]
    · simp [e, h, abs_of_neg (lt_of_not_ge h), mul_neg, neg_mul]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hterm]
  exact single_le_sum (f := fun e => w e x) (fun _ _ => (Real.exp_pos _).le) (mem_univ e)

private theorem cgf_evalSum {J : Type*} [Fintype J]
    (ν : Measure (J → ℝ)) [IsGaussian ν] (d : J → ℝ) :
    Real.log (∫ x, Real.exp (∑ j, d j * x j) ∂ν) =
      (∫ x, evalSum d x ∂ν) + variance (evalSum d) ν / 2 := by
  have hl : HasLaw (evalSum d) (gaussianReal (∫ x, evalSum d x ∂ν)
      (variance (evalSum d) ν).toNNReal) ν :=
    ⟨(evalSum d).continuous.aemeasurable, IsGaussian.map_eq_gaussianReal (μ := ν) (evalSum d)⟩
  have he := mgf_gaussianReal hl 1
  simp only [mgf, one_mul, one_pow, mul_one, Real.coe_toNNReal _ (variance_nonneg _ _)] at he
  simp_rw [← evalSum_apply]
  rw [he, Real.log_exp]

private theorem integral_eval {J : Type*} [Fintype J] [DecidableEq J]
    (m : J → ℝ) (S : Matrix J J ℝ) (j : J) :
    ∫ x : EuclideanSpace ℝ J, x j ∂(multivariateGaussian (WithLp.toLp 2 m) S) = m j := by
  rw [← EuclideanSpace.coe_proj, ContinuousLinearMap.integral_comp_id_comm,
    integral_id_multivariateGaussian]
  · rfl
  · exact IsGaussian.integrable_id

private theorem quadratic_cgf {J : Type*} [Fintype J] [DecidableEq J]
    (m : J → ℝ) (S : Matrix J J ℝ) (hS : S.PosSemidef) :
    let ν := (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
    (fun θ : J → ℝ => Real.log (∫ x, Real.exp (∑ j, θ j * x j) ∂ν)) =
      fun θ => (∑ j, θ j * m j) + (∑ j, ∑ k, θ j * θ k * S j k) / 2 := by
  let μ := multivariateGaussian (WithLp.toLp 2 m) S
  let E : EuclideanSpace ℝ J ≃L[ℝ] (J → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let ν := μ.map E
  let _ : IsGaussian ν := isGaussian_map_equiv E
  have hm (j : J) : ∫ x, x j ∂ν = m j := by
    rw [integral_map E.continuous.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
    exact integral_eval m S j
  have hc (j k : J) : covariance (fun x => x j) (fun x => x k) ν = S j k := by
    rw [covariance_map (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable E.continuous.measurable.aemeasurable]
    exact covariance_eval_multivariateGaussian hS j k
  have hν : μ.map WithLp.ofLp = ν := by
    change μ.map WithLp.ofLp = μ.map E
    rw [show (E : EuclideanSpace ℝ J → (J → ℝ)) = WithLp.ofLp from PiLp.coe_continuousLinearEquiv _ _ _]
  change (fun θ : J → ℝ => Real.log (∫ x, Real.exp (∑ j, θ j * x j) ∂(μ.map WithLp.ofLp))) = _
  rw [hν]
  funext θ
  rw [cgf_evalSum]
  have hi (j : J) : Integrable (fun x => θ j * x j) ν :=
    (IsGaussian.integrable_dual ν (ContinuousLinearMap.proj j)).const_mul _
  have hLp (j : J) : MemLp (fun x => θ j * x j) 2 ν :=
    (IsGaussian.memLp_dual ν (ContinuousLinearMap.proj j) 2 (by simp)).const_mul _
  simp only [evalSum_apply, integral_finsetSum _ (fun j _ => hi j), integral_const_mul, hm]
  rw [← covariance_self (evalSum θ).continuous.aemeasurable]
  rw [show (evalSum θ : (J → ℝ) → ℝ) = fun x => ∑ j, θ j * x j from funext (evalSum_apply θ)]
  simp only [covariance_fun_sum_fun_sum hLp hLp, covariance_const_mul_left,
    covariance_const_mul_right, hc]
  congr 2
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

private theorem line_derivative {J : Type*} [Fintype J] [DecidableEq J]
    (m : J → ℝ) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (θ : J → ℝ) (i : J) :
    HasDerivAt (fun t : ℝ =>
      let η := θ + t • (Pi.single i 1 : J → ℝ)
      (∑ j, η j * m j) + (∑ j, ∑ k, η j * η k * S j k) / 2)
      (m i + ∑ j, θ j * S i j) 0 := by
  classical
  have hs (j k : J) : S j k = S k j := hS.isHermitian.apply k j
  have hd (j : J) : HasDerivAt (fun t : ℝ => θ j + t * (Pi.single i 1 : J → ℝ) j)
      ((Pi.single i 1 : J → ℝ) j) 0 := by
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i 1 : J → ℝ) j)).const_add (θ j)
  have hlin := HasDerivAt.fun_sum (u := (univ : Finset J)) (fun j _ => (hd j).mul_const (m j))
  have hquad := HasDerivAt.fun_sum (u := (univ : Finset J)) (fun j _ =>
    HasDerivAt.fun_sum (u := (univ : Finset J)) (fun k _ => ((hd j).mul (hd k)).mul_const (S j k)))
  convert hlin.add (hquad.div_const 2) using 1
  simp only [zero_mul, add_zero, add_mul]
  simp_rw [sum_add_distrib]
  have hleft : (∑ j, ∑ k, (Pi.single i 1 : J → ℝ) j * θ k * S j k) =
      ∑ k, θ k * S i k := by
    simp_rw [mul_assoc, ← mul_sum]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hright : (∑ j, ∑ k, θ j * (Pi.single i 1 : J → ℝ) k * S j k) =
      ∑ j, θ j * S i j := by
    apply sum_congr rfl
    intro j _
    simp only [Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq',
      mem_univ, ite_true, hs j i]
  rw [hleft, hright]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

public theorem gaussianCumulants : GaussianCumulants.Stmt := by
  unfold GaussianCumulants.Stmt
  intro J _ _ m S hS
  let μ := multivariateGaussian (WithLp.toLp 2 m) S
  let E : EuclideanSpace ℝ J ≃L[ℝ] (J → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let ν := μ.map E
  let _ : IsGaussian ν := isGaussian_map_equiv E
  let K (θ : J → ℝ) := Real.log (∫ x, Real.exp (∑ j, θ j * x j) ∂ν)
  have h := logLaplaceCumulant (J → ℝ) J ν (fun j x => x j) (NeZero.ne ν)
    measurable_pi_apply (integrable_exp_sum_abs ν)
  have ht : ν.tilted (fun x : J → ℝ => ∑ j, (0 : J → ℝ) j * x j) = ν := by
    simp
  have H (k : ℕ) (a : Fin k → J) (hk : 1 ≤ k) :
      HasJointMoments ν (fun i (x : J → ℝ) => x (a i)) ∧
        iteratedFDeriv ℝ k K 0 (fun i => Pi.single (a i) 1) =
          jointCumulant ν (fun i (x : J → ℝ) => x (a i)) := by
    simpa only [ht] using h.2.2 k 0 a hk
  have hK : ContDiff ℝ ∞ K := h.2.1
  have hpoly : K = fun θ => (∑ j, θ j * m j) + (∑ j, ∑ k, θ j * θ k * S j k) / 2 :=
    quadratic_cgf m S hS
  have fderiv_line {f : (J → ℝ) → ℝ} (θ : J → ℝ) (j : J) (hf : DifferentiableAt ℝ f θ)
      {r : ℝ} (hd : HasDerivAt (fun t : ℝ => f (θ + t • Pi.single j 1)) r 0) :
      fderiv ℝ f θ (Pi.single j 1) = r := by
    have hline : HasDerivAt (fun t : ℝ => θ + t • Pi.single j 1) (Pi.single j 1) 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add θ).congr_deriv
        (one_smul _ _)
    exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique hd
  have hfirst (θ : J → ℝ) (a : Fin 1 → J) :
      iteratedFDeriv ℝ 1 K θ (fun i => Pi.single (a i) 1) =
        m (a 0) + ∑ j, θ j * S (a 0) j := by
    rw [iteratedFDeriv_one_apply]
    apply fderiv_line θ (a 0) (hK.differentiable (by simp) θ)
    rw [hpoly]
    exact line_derivative m S hS θ (a 0)
  have hsecond (θ : J → ℝ) (a : Fin 2 → J) :
      iteratedFDeriv ℝ 2 K θ (fun i => Pi.single (a i) 1) = S (a 0) (a 1) := by
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 K) θ :=
      ((hK.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by simp)) θ
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    apply fderiv_line θ (a 0) (hdiff.continuousMultilinear_apply_const _)
    change HasDerivAt (fun t : ℝ =>
      iteratedFDeriv ℝ 1 K (θ + t • Pi.single (a 0) 1) (fun i => Pi.single (Fin.tail a i) 1)) _ _
    simp_rw [hfirst, Fin.tail, Fin.succ_zero_eq_one]
    have hd (j : J) := ((hasDerivAt_id (0 : ℝ)).mul_const
      ((Pi.single (a 0) 1 : J → ℝ) j)).const_add (θ j)
    have he := (HasDerivAt.fun_sum (u := (univ : Finset J)) (fun j _ => (hd j).mul_const (S (a 1) j))).const_add (m (a 1))
    have hswap : S (a 1) (a 0) = S (a 0) (a 1) := hS.isHermitian.apply (a 0) (a 1)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul, Pi.single_apply,
      ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hswap] using he
  have hhigh (r : ℕ) (θ : J → ℝ) (a : Fin (r + 3) → J) :
      iteratedFDeriv ℝ (r + 3) K θ (fun i => Pi.single (a i) 1) = 0 := by
    induction r generalizing θ with
    | zero =>
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 K) θ :=
        ((hK.iteratedFDeriv_right (m := 2) (by simp)).differentiable (by simp)) θ
      rw [hd.iteratedFDeriv_succ_apply_left']
      change fderiv ℝ (fun x => iteratedFDeriv ℝ 2 K x (fun i => Pi.single (Fin.tail a i) 1)) θ _ = _
      have he := funext (fun x => hsecond x (Fin.tail a))
      rw [he, fderiv_const_apply, zero_apply]
    | succ r ih =>
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (r + 3) K) θ :=
        ((hK.iteratedFDeriv_right (m := r + 3) (by simp)).differentiable (by simp)) θ
      change iteratedFDeriv ℝ (r + 3 + 1) K θ (fun i => Pi.single (a i) 1) = _
      rw [hd.iteratedFDeriv_succ_apply_left']
      change fderiv ℝ (fun x => iteratedFDeriv ℝ (r + 3) K x (fun i => Pi.single (Fin.tail a i) 1)) θ _ = _
      have he := funext (fun x => ih x (Fin.tail a))
      rw [he, fderiv_const_apply, zero_apply]
  have hν : μ.map WithLp.ofLp = ν := by
    change μ.map WithLp.ofLp = μ.map E
    rw [show (E : EuclideanSpace ℝ J → (J → ℝ)) = WithLp.ofLp from PiLp.coe_continuousLinearEquiv _ _ _]
  change (∀ k (a : Fin k → J), HasJointMoments (μ.map WithLp.ofLp) (fun i x => x (a i))) ∧ _
  rw [hν]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a
    cases k with
    | zero =>
      intro Q
      have hQ : Q = ∅ := Finset.eq_empty_of_forall_notMem fun i => i.elim0
      rw [hQ]
      simpa only [prod_empty] using (integrable_const (μ := ν) (1 : ℝ))
    | succ k => exact (H (k + 1) a (by omega)).1
  · intro a
    rw [← (H 1 a (by omega)).2, hfirst]
    simp
  · intro a
    exact (H 2 a (by omega)).2.symm.trans (hsecond 0 a)
  · intro k a hk
    obtain ⟨r, hr⟩ : ∃ r : ℕ, k = r + 3 := ⟨k - 3, by omega⟩
    subst k
    exact (H (r + 3) a (by omega)).2.symm.trans (hhigh r 0 a)

end Phi44.Proofs

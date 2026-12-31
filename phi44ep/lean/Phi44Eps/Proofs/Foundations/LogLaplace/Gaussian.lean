module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.LogLaplace.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-!
# Cumulants of a Gaussian family

Proof of `GaussianCumulants.Stmt` (paper line 1956 and Section 12): the logarithm of the Laplace transform is a polynomial of degree two, so its derivatives of order at least three vanish.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Phi44Eps.Proofs

private theorem iteratedFDeriv_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ) (x : E) : iteratedFDeriv ℝ (n + 3) (fun t => A t + B t t) x = 0 := by
  have h1 : fderiv ℝ (fun t => A t + B t t) = fun t => A + (B + B.flip) t := by
    funext t
    refine ((A.hasFDerivAt (x := t)).add ((B.hasFDerivAt (x := t)).clm_apply (hasFDerivAt_id t))).fderiv.trans ?_
    ext d
    simp
  have h2 : fderiv ℝ (fun t => A + (B + B.flip) t) = fun _ => B + B.flip := by
    funext t
    exact ((B + B.flip).hasFDerivAt (x := t)).const_add A |>.fderiv
  ext m
  rw [iteratedFDeriv_succ_apply_right, h1, iteratedFDeriv_succ_apply_right, h2, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
  simp

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {F : ι → Ω → ℝ}

private theorem hasGaussianLaw_linear (hF : HasGaussianLaw (fun ω i => F i ω) μ) (t : ι → ℝ) :
    HasGaussianLaw (fun ω => ∑ i, t i * F i ω) μ := by
  have h := hF.map_fun (∑ i, t i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
  simpa only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using h

private theorem mgf_linear (hF : HasGaussianLaw (fun ω i => F i ω) μ) (t : ι → ℝ) :
    ∫ ω, Real.exp (∑ i, t i * F i ω) ∂μ =
      Real.exp ((∫ ω, ∑ i, t i * F i ω ∂μ) + Var[fun ω => ∑ i, t i * F i ω; μ] / 2) := by
  have hX := hasGaussianLaw_linear hF t
  have h := mgf_gaussianReal ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩ 1
  simpa only [mgf, one_mul, mul_one, one_pow, Real.coe_toNNReal _ (variance_nonneg _ _)] using h

private theorem integrable_linear (hF : HasGaussianLaw (fun ω i => F i ω) μ) (t : ι → ℝ) :
    Integrable (fun ω => Real.exp (∑ i, t i * F i ω)) μ := by
  by_contra h
  have h' := mgf_linear hF t
  rw [integral_undef h] at h'
  exact (Real.exp_pos _).ne h'

private theorem logLaplace_quadratic (hF : HasGaussianLaw (fun ω i => F i ω) μ) :
    ∃ (A : (ι → ℝ) →L[ℝ] ℝ) (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ), logLaplace μ F = fun t => A t + B t t := by
  have := hF.isProbabilityMeasure
  have hL (i : ι) : MemLp (F i) 2 μ := (hF.eval i).memLp_two
  let p (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨∑ i, (∫ ω, F i ω ∂μ) • p i, ∑ i, ∑ j, (cov[F i, F j; μ] / 2) • (p i).smulRight (p j), funext fun t => ?_⟩
  rw [logLaplace, mgf_linear hF, Real.log_exp]
  congr 1
  · rw [integral_finsetSum _ fun i _ => ((hL i).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, _root_.sum_apply, smul_apply, smul_eq_mul, p, ContinuousLinearMap.proj_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  · rw [variance_fun_sum' fun i _ => (hL i).const_mul (t i), sum_div]
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, p, ContinuousLinearMap.proj_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring

/-- The joint moments of a Gaussian family exist, and its cumulants of order at least three vanish. -/
public theorem gaussianCumulants : GaussianCumulants.Stmt := by
  intro Ω _ μ ι _ _ F hF
  have := hF.isProbabilityMeasure
  have hY (i : ι) : AEMeasurable (F i) μ := (hF.eval i).aemeasurable
  have hD := (jointCumulantDerivative Ω μ ι F hY (integrable_linear hF)).2
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have ht : (μ.tilted fun w => ∑ k, (0 : ι → ℝ) k * F k w) = μ := by
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, tilted_const]
  constructor
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · have := Fintype.card_eq_zero_iff.mp h0
      intro Q
      simp [Finset.eq_empty_of_isEmpty Q]
    · have h := (hD _ h0 e 0).1
      rw [ht] at h
      exact LogLaplace.hasJointMoments_equiv e h
  · intro h3
    have h := (hD _ (by omega) e 0).2
    obtain ⟨A, B, hq⟩ := logLaplace_quadratic hF
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h3
    rw [ht, LogLaplace.jointCumulant_equiv μ e F, hq] at h
    rw [← h]
    have h0 (m : ℕ) (hm : m = n + 3) : iteratedFDeriv ℝ m (fun t => A t + B t t) 0 = 0 := by
      subst hm
      exact iteratedFDeriv_quadratic A B n 0
    rw [h0 _ hn]
    rfl

end Phi44Eps.Proofs

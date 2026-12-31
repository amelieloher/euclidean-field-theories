module

public import YMFlow.M2.Proofs.GaussEquation.GenV
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import YMFlow.M1.Statements.Facts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: `φ_h`, the `O(ϑ)` bound and the symmetry of `D2int` (generic `W`)

For `h` of class `C²` with polynomial bounds and `φ(ϑ) = E h(XX A J T ϑ x)`:
* `D2int A u w = D2int A w u` (symmetry of `D²h`);
* `|φ(ϑ) - φ(0)| ≤ Mϑ` on `(0,1]` (`φ(ϑ) - φ(0) = ∫_0^ϑ φ'`, `φ'` continuous on `[0,1]` after the
  Gaussian integration by parts), so `(φ(ϑ) - φ(0))/ϑ` is integrable on `[0,1]` (09:133);
* `φ_h(A) = ∫_0^1 (φ_A(ϑ) - φ_A(0)) dϑ/ϑ` has the derivative `∫_0^1 E Dh(XX A J T ϑ x) dϑ` in `A` (09:129-131).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {h : W → ℝ} {C : ℝ} {q : ℕ}

omit [Fintype ι] in
theorem D2int_symm (μ : Measure (EuclideanSpace ℝ ι)) (hh : ContDiff ℝ 2 h) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (A u w : W) :
    Lib.Taylor.D2int μ h J T A u w = Lib.Taylor.D2int μ h J T A w u := by
  unfold Lib.Taylor.D2int
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact ContDiffAt.isSymmSndFDerivAt (n := 2) hh.contDiffAt (by simp) u w

omit [NormedSpace ℝ W] in
theorem PB_nonneg' {V : Type} [NormedAddCommGroup V] {Ψ : W → V} (hb : Lib.Taylor.PB Ψ C q) : 0 ≤ C := by
  have := hb 0
  simp only [norm_zero, add_zero, one_pow, mul_one] at this
  exact (norm_nonneg _).trans this

/-- The derivative of `φ` in `ϑ` after the integration by parts (as in `interp_core`). -/
def dphi [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (h : W → ℝ) (A J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (θ : ℝ) : ℝ :=
  (∫ x, fderiv ℝ h (Lib.Taylor.XX A J T θ x) (A - J) ∂μ) -
    θ * ∑ i, ∑ j, S i j * ∫ x, fderiv ℝ (fderiv ℝ h) (Lib.Taylor.XX A J T θ x)
      (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ

theorem continuousOn_dphi [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    (S : Matrix ι ι ℝ) (hh : ContDiff ℝ 2 h) (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q)
    (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    ContinuousOn (dphi μ S h A J T) (Icc 0 1) := by
  have hC := PB_nonneg' h1
  have h2' := Lib.Taylor.PB_of_PB2 hC h2
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  refine ContinuousOn.sub ?_ (continuousOn_id.mul ?_)
  · exact Lib.Taylor.continuousOn_gint μ (Ψ := fun w => fderiv ℝ h w (A - J))
      (hcd.clm_apply continuous_const) (h1.apply (A - J)) A J T
  · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact continuousOn_const.mul (Lib.Taylor.continuousOn_second μ hh h2' A J T _ _)

/-- `|φ(ϑ) - φ(0)| ≤ Mϑ`: the quotient is bounded on `(0,1]`. -/
theorem quot_bound [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hh : ContDiff ℝ 2 h)
    (h0 : Lib.Taylor.PB h C q) (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q) (A J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    ∃ M, ∀ θ ∈ Ioc (0 : ℝ) 1, ‖((∫ x, h (Lib.Taylor.XX A J T θ x) ∂(multivariateGaussian 0 S)) -
      ∫ x, h (Lib.Taylor.XX A J T 0 x) ∂(multivariateGaussian 0 S)) / θ‖ ≤ M := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hμ
  have hC := PB_nonneg' h1
  have h2' := Lib.Taylor.PB_of_PB2 hC h2
  have hgc := continuousOn_dphi μ S hh h1 h2 A J T
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  refine ⟨M, fun θ hθ => ?_⟩
  have hφc : ContinuousOn (fun θ : ℝ => ∫ x, h (Lib.Taylor.XX A J T θ x) ∂μ) (Icc 0 θ) :=
    (Lib.Taylor.continuousOn_gint μ hh.continuous h0 A J T).mono (Icc_subset_Icc le_rfl hθ.2)
  have hsub : Icc 0 θ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hθ.2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1.le hφc
    (fun t ht => Lib.Taylor.deriv_phi_eq Lib.Gaussian.ibpStmt hS hh h0 h1 h2' A J T
      ⟨ht.1, lt_of_lt_of_le ht.2 hθ.2⟩)
    ((hgc.mono hsub).intervalIntegrable_of_Icc hθ.1.le)
  have hle : ‖∫ t in (0 : ℝ)..θ, dphi μ S h A J T t‖ ≤ M * |θ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hθ.1.le] at ht
      exact hM t ⟨ht.1.le, ht.2.trans hθ.2⟩
  have e : (fun t => dphi μ S h A J T t) = fun t => (∫ x, fderiv ℝ h (Lib.Taylor.XX A J T t x) (A - J) ∂μ) -
      t * ∑ i, ∑ j, S i j * ∫ x, fderiv ℝ (fderiv ℝ h) (Lib.Taylor.XX A J T t x)
        (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ := rfl
  rw [e, hint] at hle
  rw [norm_div, Real.norm_of_nonneg hθ.1.le, div_le_iff₀ hθ.1]
  rw [sub_zero, abs_of_pos hθ.1] at hle
  exact hle

theorem continuousOn_quot (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h0 : Lib.Taylor.PB h C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    ContinuousOn (fun θ : ℝ => ((∫ x, h (Lib.Taylor.XX A J T θ x) ∂μ) - ∫ x, h (Lib.Taylor.XX A J T 0 x) ∂μ) / θ)
      (Ioc 0 1) := by
  refine ContinuousOn.div ?_ continuousOn_id fun θ hθ => hθ.1.ne'
  exact ((Lib.Taylor.continuousOn_gint μ hh.continuous h0 A J T).mono Ioc_subset_Icc_self).sub
    continuousOn_const

/-- The integrand of `φ_h` is integrable on `[0,1]` (09:133, "the integral converges"). -/
theorem intervalIntegrable_quot [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hh : ContDiff ℝ 2 h) (h0 : Lib.Taylor.PB h C q) (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q) (A J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    IntervalIntegrable (fun θ : ℝ => ((∫ x, h (Lib.Taylor.XX A J T θ x) ∂(multivariateGaussian 0 S)) -
      ∫ x, h (Lib.Taylor.XX A J T 0 x) ∂(multivariateGaussian 0 S)) / θ) volume 0 1 := by
  obtain ⟨M, hM⟩ := quot_bound hS hh h0 h1 h2 A J T
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ⟨?_, ?_⟩
  · exact (continuousOn_quot _ hh h0 A J T).aestronglyMeasurable measurableSet_Ioc
  · exact HasFiniteIntegral.restrict_of_bounded (C := M) measure_Ioc_lt_top
      (ae_restrict_of_forall_mem measurableSet_Ioc hM)

/-- `φ_h(A) = ∫_0^1 (φ_A(ϑ) - φ_A(0)) dϑ/ϑ` (09:131). -/
def phiH (μ : Measure (EuclideanSpace ℝ ι)) (h : W → ℝ) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)
    (A : W) : ℝ :=
  ∫ θ in (0 : ℝ)..1, ((∫ x, h (Lib.Taylor.XX A J T θ x) ∂μ) - ∫ x, h (Lib.Taylor.XX A J T 0 x) ∂μ) / θ

/-- The derivative of the integrand of `φ_h` in `A`: `ϑ⁻¹ · ϑ E Dh = E Dh`. -/
theorem hasFDerivAt_quot [FiniteDimensional ℝ W] (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h0 : Lib.Taylor.PB h C q) (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ}
    (hθ : θ ∈ Ioc (0 : ℝ) 1) (A : W) :
    HasFDerivAt (fun A' => ((∫ x, h (Lib.Taylor.XX A' J T θ x) ∂μ) - ∫ x, h (Lib.Taylor.XX A' J T 0 x) ∂μ) / θ)
      (∫ x, fderiv ℝ h (Lib.Taylor.XX A J T θ x) ∂μ) A := by
  have hd := Lib.Taylor.hasFDerivAt_gint1 μ (hh.of_le (by norm_num)) h0 h1 J T hθ.1.le hθ.2 A
  have h3 : HasFDerivAt (fun A' => θ⁻¹ • ((∫ x, h (Lib.Taylor.XX A' J T θ x) ∂μ) - ∫ x, h (J + T x) ∂μ))
      (θ⁻¹ • ∫ x, θ • fderiv ℝ h (Lib.Taylor.XX A J T θ x) ∂μ) A :=
    (hd.sub_const (∫ x, h (J + T x) ∂μ)).const_smul θ⁻¹
  have hf : (fun A' => ((∫ x, h (Lib.Taylor.XX A' J T θ x) ∂μ) - ∫ x, h (Lib.Taylor.XX A' J T 0 x) ∂μ) / θ) =
      fun A' => θ⁻¹ • ((∫ x, h (Lib.Taylor.XX A' J T θ x) ∂μ) - ∫ x, h (J + T x) ∂μ) := by
    funext A'
    simp only [Lib.Taylor.XX_zero, smul_eq_mul]
    ring
  rw [hf]
  refine h3.congr_fderiv ?_
  rw [integral_smul, smul_smul, inv_mul_cancel₀ hθ.1.ne', one_smul]

/-- **`∂φ_h`** (09:129-131): the derivative of `φ_h` at `A0` is `∫_0^1 E Dh(XX A0 J T ϑ x) dϑ`. -/
theorem hasFDerivAt_phiH [DecidableEq ι] [FiniteDimensional ℝ W] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hh : ContDiff ℝ 2 h) (h0 : Lib.Taylor.PB h C q) (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (A0 : W) :
    HasFDerivAt (phiH (multivariateGaussian 0 S) h J T)
      (∫ θ in (0 : ℝ)..1, ∫ x, fderiv ℝ h (Lib.Taylor.XX A0 J T θ x) ∂(multivariateGaussian 0 S)) A0 := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hμ
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hI : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  set K0 : ℝ := C * (1 + (‖J‖ + ‖T‖)) ^ q * Mq μ q * (2 + ‖A0‖) ^ q with hK0
  unfold phiH
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (E := ℝ) (H := W)
    (F := fun A θ => ((∫ x, h (Lib.Taylor.XX A J T θ x) ∂μ) - ∫ x, h (Lib.Taylor.XX A J T 0 x) ∂μ) / θ)
    (F' := fun A θ => ∫ x, fderiv ℝ h (Lib.Taylor.XX A J T θ x) ∂μ)
    (s := ball A0 1) (bound := fun _ => K0) (ball_mem_nhds A0 one_pos) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun A => ?_
    rw [hI]
    exact (continuousOn_quot μ hh h0 A J T).aestronglyMeasurable measurableSet_Ioc
  · exact intervalIntegrable_quot hS hh h0 h1 h2 A0 J T
  · rw [hI]
    exact ((Lib.Taylor.continuousOn_gint μ hcd h1 A0 J T).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · refine ae_of_all _ fun θ hθ A hA => ?_
    rw [hI] at hθ
    refine (norm_gint_le μ h1 J T hθ.1.le hθ.2 A).trans ?_
    have hM : 0 ≤ Mq μ q := Mq_nonneg μ q
    have hC := PB_nonneg' h1
    have hA' : 1 + ‖A‖ ≤ 2 + ‖A0‖ := by
      rw [mem_ball_iff_norm] at hA
      have := norm_sub_norm_le A A0
      linarith
    rw [hK0]
    gcongr
  · exact ae_of_all _ fun θ hθ A _ => by
      rw [hI] at hθ
      exact hasFDerivAt_quot μ hh h0 h1 J T hθ A

/-- `(∫_0^1 E Dh(X_ϑ) dϑ)(u) = Phi A u`. -/
theorem iint_fderiv_apply (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (A u : W) :
    (∫ θ in (0 : ℝ)..1, ∫ x, fderiv ℝ h (Lib.Taylor.XX A J T θ x) ∂μ) u = Lib.Taylor.Phi_Interpolation μ h J T A u := by
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  rw [ContinuousLinearMap.intervalIntegral_apply
    ((Lib.Taylor.continuousOn_gint μ hcd h1 A J T).intervalIntegrable_of_Icc zero_le_one)]
  unfold Lib.Taylor.Phi_Interpolation
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le zero_le_one] at hθ
  exact ContinuousLinearMap.integral_apply (Lib.Taylor.integrable_PB μ hcd h1 A J T hθ.1 hθ.2) u

end YMFlow.M2.Proofs.GaussEquation

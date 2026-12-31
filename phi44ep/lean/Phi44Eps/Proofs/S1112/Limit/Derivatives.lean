module

public import Phi44Eps.Proofs.S1112.Limit.JointLaws
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-! The second formula of (e.scal.laplace), paper lines 3828 and 3846. -/

public section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingLimit

variable {ε : ℝ} {ι : Type} [Fintype ι]

private noncomputable def cutJointLaw (ε ℓ R : ℝ) (f : ι → Space → ℝ) : Measure (ι → ℝ) :=
  (criticalCutLaw ε 1 (ℓ * R) 0).map fun φ i => rescaledField ε R (f i) φ

private theorem fixed_ratio_law (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hW : ∀ q, IsCc q → Tendsto (fun R : ℝ => runningW ε 1 (criticalMass ε 1) R q) atTop (𝓝 (fixedW ε q)))
    (f : ι → Space → ℝ) (hf : ∀ i, IsCc (f i)) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ∃ ν : Measure (ι → ℝ), HasExpMoments ν ∧
      ConvergesWithMoments (fun R : ℝ => cutJointLaw ε ℓ R f) atTop ν ∧
      ∀ t : ι → ℝ, ∫ y, Real.exp (∑ i, t i * y i) ∂ν =
        Real.exp (fixedW ε (dilateTest ε ℓ⁻¹ (fun x => ∑ i, t i * f i x))) := by
  have hℓ0 := one_pos.trans_le hℓ
  have hE : ∀ᶠ R in atTop, HasExpMoments (cutJointLaw ε ℓ R f) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact joint_expMoments (cut_expMoments hε one_pos (mul_pos hℓ0 (one_pos.trans_le hR))) hR f hf
  have hLap (t : ι → ℝ) : Tendsto (fun R : ℝ => ∫ y, Real.exp (∑ i, t i * y i) ∂cutJointLaw ε ℓ R f)
      atTop (𝓝 (Real.exp (fixedW ε (dilateTest ε ℓ⁻¹ (fun x => ∑ i, t i * f i x))))) := by
    let q := fun x => ∑ i, t i * f i x
    have hq : IsCc q := isCc_linear f hf t
    have h := (hW _ (isCc_dilate ε hq (inv_pos.2 hℓ0))).comp (tendsto_id.const_mul_atTop hℓ0)
    refine ((Real.continuous_exp.tendsto _).comp h).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [cutJointLaw, laplace_map hR _ _ hf]
    change Real.exp (runningW ε 1 (criticalMass ε 1) (ℓ * R) (dilateTest ε ℓ⁻¹ q)) = _
    rw [runningW, unitSource_dilate ε q (one_pos.trans_le hR) hℓ0]
    have hE' := cut_expMoments hε (one_pos : 0 < (1 : ℝ≥0∞)) (mul_pos hℓ0 (one_pos.trans_le hR))
    have hP := hE'.1
    exact Real.exp_log (integral_exp_pos (exp_integrable hE' hR hq))
  obtain ⟨ν, hν, hc, -⟩ := convergenceFromLaplace ι ℝ atTop (fun R => cutJointLaw ε ℓ R f) hE
    (fun t => ⟨_, hLap t⟩)
  exact ⟨ν, hν, hc, fun t => tendsto_nhds_unique
    (hc _ (by fun_prop) (Convergence.linear_expBound t)).2.2 (hLap t)⟩

private theorem cut_mean_zero (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    {ℓ R : ℝ} (hℓ : 1 ≤ ℓ) (hR : 1 ≤ R) {f : Space → ℝ} (hf : IsCc f) :
    ∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε 1 (ℓ * R) 0 = 0 := by
  let μ := criticalCutLaw ε 1 (ℓ * R) 0
  have hr := mul_pos (one_pos.trans_le hℓ) (one_pos.trans_le hR)
  have hgb := (susceptibilityThresholdDivergence ε hε 1 one_pos).1
  have hJ := LatticeChain.isInteractionKernel_cut hε (criticalMass ε 1) hr
  have hflip : μ.map (fun φ => -φ) = μ := spinFlip.2 1 _ _ hgb hJ
  have hm : Measurable (fun φ : Field => -φ) := by fun_prop
  have hneg (φ : Field) : rescaledField ε R f (-φ) = - rescaledField ε R f φ := by
    simp only [rescaledField, fieldPairing, Pi.neg_apply, mul_neg, tsum_neg]
  have h := integral_map (μ := μ) hm.aemeasurable (rescaledField_continuous (ε := ε) hR hf).aestronglyMeasurable
  rw [hflip] at h
  simp only [hneg, integral_neg] at h
  change ∫ φ, rescaledField ε R f φ ∂μ = 0
  linarith

private theorem running_second (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    {ℓ R : ℝ} (hℓ : 1 ≤ ℓ) (hR : 1 ≤ R) {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) :
    runningWDeriv ε 1 (criticalMass ε 1) (ℓ * R) 0
      ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q] =
      ∫ y, y 0 * y 1 ∂cutJointLaw ε ℓ R ![f,q] := by
  have hℓ0 := one_pos.trans_le hℓ
  have hz : unitSource ε (ℓ * R) 0 = 0 := by ext x; simp [unitSource]
  rw [runningWDeriv, hz, logZDeriv, jointCumulant_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    unitSource_dilate ε _ (one_pos.trans_le hR) hℓ0]
  change (∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalCutLaw ε 1 (ℓ * R) 0) -
    (∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε 1 (ℓ * R) 0) *
    (∫ φ, rescaledField ε R q φ ∂criticalCutLaw ε 1 (ℓ * R) 0) = _
  rw [cut_mean_zero hε hℓ hR hf, zero_mul, sub_zero, cutJointLaw]
  rw [integral_map (Measurable.of_eval (fun i : Fin 2 => (rescaledField_continuous hR
    (show IsCc (![f,q] i) from by fin_cases i <;> assumption)).measurable)).aemeasurable
    (by fun_prop : Continuous (fun y : Fin 2 → ℝ => y 0 * y 1)).aestronglyMeasurable]
  rfl

private theorem product_expBounded : ExpBounded (fun y : Fin 2 → ℝ => y 0 * y 1) := by
  refine ⟨2, fun y => ?_⟩
  have h0 := Real.add_one_le_exp (|y 0|)
  have h1 := Real.add_one_le_exp (|y 1|)
  have h2 : |y 0| * |y 1| ≤ Real.exp |y 0| * Real.exp |y 1| :=
    mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  rw [abs_mul, Fin.sum_univ_two]
  exact h2.trans ((Real.exp_le_exp.2 (by linarith [abs_nonneg (y 0), abs_nonneg (y 1)])).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))

/-- At fixed ratio the second moment is the second derivative of the limiting functional.
The outer limit is identified by the Laplace transforms, as in line 3846. -/
theorem derivative_limit (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hW : ∀ q, IsCc q → Tendsto (fun R : ℝ => runningW ε 1 (criticalMass ε 1) R q) atTop (𝓝 (fixedW ε q)))
    (hD : ∀ f q, IsCc f → IsCc q → Tendsto (fun R : ℝ => runningWDeriv ε 1 (criticalMass ε 1) R 0 ![f,q])
      atTop (𝓝 (fixedWDeriv ε 0 ![f,q])))
    (hL : ∀ f, IsCc f → ∃ w : ℝ,
      Tendsto (fun R : ℝ => ∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε 1) atTop (𝓝 (Real.exp w)) ∧
      Tendsto (fun ℓ : ℝ => fixedW ε (dilateTest ε ℓ⁻¹ f)) atTop (𝓝 w))
    {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q)
    (hE : HasExpMoments (scalingLaw ε ![f,q]))
    (hconv : ConvergesWithMoments (fun R : ℝ => rescaledLaw ε 1 R ![f,q]) atTop (scalingLaw ε ![f,q])) :
    Tendsto (fun ℓ : ℝ => fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f,dilateTest ε ℓ⁻¹ q]) atTop
      (𝓝 (∫ y, y 0 * y 1 ∂scalingLaw ε ![f,q])) := by
  let F : Fin 2 → Space → ℝ := ![f,q]
  have hF (i : Fin 2) : IsCc (F i) := by fin_cases i <;> assumption
  have key (ℓ : ℝ) : ∃ ν : Measure (Fin 2 → ℝ), HasExpMoments ν ∧
      (1 ≤ ℓ → (∀ t : Fin 2 → ℝ, ∫ y, Real.exp (∑ i, t i * y i) ∂ν =
        Real.exp (fixedW ε (dilateTest ε ℓ⁻¹ (fun x => ∑ i, t i * F i x)))) ∧
        ∫ y, y 0 * y 1 ∂ν = fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f,dilateTest ε ℓ⁻¹ q]) := by
    by_cases hℓ : 1 ≤ ℓ
    · obtain ⟨ν, hν, hc, hLap⟩ := fixed_ratio_law hε hW F hF hℓ
      refine ⟨ν, hν, fun _ => ⟨hLap, ?_⟩⟩
      have hℓ0 := one_pos.trans_le hℓ
      have hd := (hD _ _ (isCc_dilate ε hf (inv_pos.2 hℓ0)) (isCc_dilate ε hq (inv_pos.2 hℓ0))).comp
        (tendsto_id.const_mul_atTop hℓ0)
      have hm := (hc _ (by fun_prop) product_expBounded).2.2
      exact tendsto_nhds_unique hm (hd.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR =>
        running_second hε hℓ hR hf hq))
    · exact ⟨scalingLaw ε F, hE, fun h => (hℓ h).elim⟩
  choose ν hν using key
  have hLap (t : Fin 2 → ℝ) : Tendsto (fun ℓ => ∫ y, Real.exp (∑ i, t i * y i) ∂ν ℓ)
      atTop (𝓝 (∫ y, Real.exp (∑ i, t i * y i) ∂scalingLaw ε F)) := by
    obtain ⟨w, hw, hlim⟩ := hL _ (isCc_linear F hF t)
    have h := (hconv _ (by fun_prop) (Convergence.linear_expBound t)).2.2
    have he := tendsto_nhds_unique h (hw.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR =>
      (laplace_map hR (criticalLaw ε 1) F hF t).symm))
    rw [he]
    exact ((Real.continuous_exp.tendsto w).comp hlim).congr' ((eventually_ge_atTop (1 : ℝ)).mono
      fun ℓ hℓ => ((hν ℓ).2 hℓ).1 t |>.symm)
  obtain ⟨ν', -, hc, hu⟩ := convergenceFromLaplace (Fin 2) ℝ atTop ν
    (Eventually.of_forall fun ℓ => (hν ℓ).1) (fun t => ⟨_, hLap t⟩)
  have he := hu (scalingLaw ε F) hE hLap
  rw [← he] at hc
  exact (hc _ (by fun_prop) product_expBounded).2.2.congr' ((eventually_ge_atTop (1 : ℝ)).mono
    fun ℓ hℓ => ((hν ℓ).2 hℓ).2)

end Phi44Eps.Proofs.ScalingLimit

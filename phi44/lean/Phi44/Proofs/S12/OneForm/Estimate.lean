module

public import Phi44.Proofs.S12.OneForm.Smooth
import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith

/-! The drift estimate on compactly supported tests for (e.oneform), paper lines 4151–4155. -/

public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem normSquarePartial {a : (X → ℝ) → ℂ}
    (ha : Differentiable ℝ a) (i : X) (z : X → ℝ) :
    sitePartial i (fun z => ‖a z‖ ^ 2) z = 2 * (conj (a z) * partialAt a i z).re := by
  let R := Complex.reCLM
  let I := Complex.imCLM
  have he : (fun z => ‖a z‖ ^ 2) = fun z => (R (a z)) ^ 2 + (I (a z)) ^ 2 := by
    funext w
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [R, I]
    ring
  rw [he]
  have hR := (R.hasFDerivAt.comp z (ha z).hasFDerivAt).pow 2
  have hI := (I.hasFDerivAt.comp z (ha z).hasFDerivAt).pow 2
  unfold sitePartial
  rw [show fderiv ℝ (fun z => R (a z) ^ 2 + I (a z) ^ 2) z = _ from (hR.add hI).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul,
    ContinuousLinearMap.comp_apply, Function.comp_apply, partialAt, R, I, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem componentEstimate {H : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    [IsFiniteMeasure (gibbsLaw H)] (i : X) :
    (∫ z, (sitePartial i H z)^2 * ‖a z‖^2 ∂gibbsLaw H) ≤
      (∫ z, sitePartial i (sitePartial i H) z * ‖a z‖^2 ∂gibbsLaw H) +
        (1 / 4) * (∫ z, (sitePartial i H z)^2 * ‖a z‖^2 ∂gibbsLaw H) +
          4 * (∫ z, ‖partialAt a i z‖^2 ∂gibbsLaw H) := by
  let μ := gibbsLaw H
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (gibbsLaw H))
  let q := sitePartial i H
  let f := fun z => ‖a z‖ ^ 2
  have hq : ContDiff ℝ ∞ q := smoothPartial hH i
  have hf : ContDiff ℝ ∞ f := by
    simp_rw [f, Complex.sq_norm, Complex.normSq_apply, ← Complex.reCLM_apply, ← Complex.imCLM_apply]
    exact ((Complex.reCLM.contDiff.comp ha).mul (Complex.reCLM.contDiff.comp ha)).add
      ((Complex.imCLM.contDiff.comp ha).mul (Complex.imCLM.contDiff.comp ha))
  have hfc : HasCompactSupport f := hac.mono fun z hz hzero => hz (by simp [f, hzero])
  have hdq := smoothPartial hq i
  have hdf := smoothPartial hf i
  have h₁ : Integrable (fun z => q z ^ 2 * f z) μ :=
    ((hq.continuous.pow 2).mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have h₂ : Integrable (fun z => q z * sitePartial i f z) μ :=
    (hq.continuous.mul hdf.continuous).integrable_of_hasCompactSupport (compactPartial hfc i).mul_left
  have h₃ : Integrable (fun z => ‖partialAt a i z‖ ^ 2) μ :=
    ((smoothPartial ha i).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((compactPartial hac i).mono fun z hz hzero => hz (by simp [hzero]))
  have hibp := HsBl.adjPartial_integral (hH.of_le (by simp)) (hq.differentiable (by simp))
    (hf.of_le (by simp)) hfc i (HsBl.continuous_partial_locallyBounded (hq.of_le (by simp)) i)
  have he (z : X → ℝ) : q z * HsBl.adjPartial H i f z =
      q z ^ 2 * f z - q z * sitePartial i f z := by
    unfold HsBl.adjPartial q
    ring
  simp_rw [he] at hibp
  rw [integral_sub h₁ h₂] at hibp
  have hYoung : (∫ z, q z * sitePartial i f z ∂μ) ≤
      (1 / 4) * (∫ z, q z ^ 2 * f z ∂μ) + 4 * ∫ z, ‖partialAt a i z‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h₁.const_mul _) (h₃.const_mul _)]
    refine integral_mono h₂ ((h₁.const_mul _).add (h₃.const_mul _)) fun z => ?_
    have hC := Complex.abs_re_le_norm (conj (a z) * partialAt a i z)
    rw [norm_mul, Complex.norm_conj] at hC
    have habs : |q z * (conj (a z) * partialAt a i z).re| ≤
        |q z| * (‖a z‖ * ‖partialAt a i z‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
    have hreal := (le_abs_self _).trans habs
    have hsq := sq_nonneg (|q z| * ‖a z‖ / 2 - 2 * ‖partialAt a i z‖)
    simp only [sitePartial, f] at hreal ⊢
    rw [show (fderiv ℝ f z) (Pi.single i 1) = _ from
      normSquarePartial (ha.differentiable (by simp)) i z]
    nlinarith only [hreal, hsq, sq_abs (q z)]
  change (∫ z, q z ^ 2 * f z ∂μ) ≤ _
  change (∫ z, q z ^ 2 * f z ∂μ) - (∫ z, q z * sitePartial i f z ∂μ) =
    (∫ z, sitePartial i q z * f z ∂μ) at hibp
  linarith only [hibp, hYoung]

theorem smoothDriftEstimate {H : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ} {C : ℝ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    [IsFiniteMeasure (gibbsLaw H)]
    (hTrace : ∀ z, (∑ i, sitePartial i (sitePartial i H) z) ≤
      C + (1 / 4) * ∑ i, (sitePartial i H z)^2) :
    (∫ z, (∑ i, (sitePartial i H z)^2) * ‖a z‖^2 ∂gibbsLaw H) ≤
      2 * C * (∫ z, ‖a z‖^2 ∂gibbsLaw H) +
        8 * ∑ i, ∫ z, ‖partialAt a i z‖^2 ∂gibbsLaw H := by
  let μ := gibbsLaw H
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (gibbsLaw H))
  let q := fun z => ∑ i, (sitePartial i H z) ^ 2
  let d := fun z => ∑ i, sitePartial i (sitePartial i H) z
  let f := fun z => ‖a z‖ ^ 2
  have hf : Continuous f := ha.continuous.norm.pow 2
  have hfc : HasCompactSupport f := hac.mono fun z hz hzero => hz (by simp [f, hzero])
  have hq (i : X) : Continuous (sitePartial i H) := (smoothPartial hH i).continuous
  have hd (i : X) : Continuous (sitePartial i (sitePartial i H)) :=
    (smoothPartial (smoothPartial hH i) i).continuous
  have hi (i : X) : Integrable (fun z => (sitePartial i H z)^2 * f z) μ :=
    (((hq i).pow 2).mul hf).integrable_of_hasCompactSupport hfc.mul_left
  have hj (i : X) : Integrable (fun z => sitePartial i (sitePartial i H) z * f z) μ :=
    ((hd i).mul hf).integrable_of_hasCompactSupport hfc.mul_left
  have hqi : Integrable (fun z => q z * f z) μ := by
    simp only [q, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hi i
  have hdi : Integrable (fun z => d z * f z) μ := by
    simp only [d, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hj i
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    componentEstimate hH ha hac i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← integral_finsetSum _ (fun i _ => hi i),
    ← integral_finsetSum _ (fun i _ => hj i)] at hsum
  simp only [← Finset.sum_mul] at hsum
  change (∫ z, q z * f z ∂μ) ≤ (∫ z, d z * f z ∂μ) +
    1 / 4 * (∫ z, q z * f z ∂μ) + 4 * ∑ i, ∫ z, ‖partialAt a i z‖ ^ 2 ∂μ at hsum
  have htrace : (∫ z, d z * f z ∂μ) ≤ C * (∫ z, f z ∂μ) +
      (1 / 4) * ∫ z, q z * f z ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    have hcf := (hf.integrable_of_hasCompactSupport (μ := μ) hfc).const_mul C
    rw [← integral_add hcf (hqi.const_mul _)]
    refine integral_mono hdi (hcf.add (hqi.const_mul _)) fun z => ?_
    have ht := mul_le_mul_of_nonneg_right (hTrace z) (sq_nonneg ‖a z‖)
    change d z * f z ≤ (C + 1 / 4 * q z) * f z at ht
    simpa only [add_mul, mul_assoc] using ht
  change (∫ z, q z * f z ∂μ) ≤ 2 * C * (∫ z, f z ∂μ) +
    8 * ∑ i, ∫ z, ‖partialAt a i z‖ ^ 2 ∂μ
  linarith only [hsum, htrace]

end Phi44.Proofs.OneForm

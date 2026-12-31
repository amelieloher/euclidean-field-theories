module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Envelope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# GaussianNeumannEnvelope

The angle alternative to the field estimate at L3312, with the Hessian locality in L3349.

-/

public section

open MeasureTheory ProbabilityTheory Finset Real Set Matrix
open scoped Matrix

namespace SigmaModel.Bg
namespace GaussianInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem field_derivative {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (m : ι → ℝ)
    {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {a : ι → ℝ} (ha : ∀ x j, |coordDeriv j f x| ≤ a j) (i : ι) :
    ContDiff ℝ 1 (fun z => gaussianG0 P m f z i) ∧
      ∀ z j, |coordDeriv j (fun x => gaussianG0 P m f x i) z| ≤ a j * sqrt (P i i) := by
  let ν := gaussianCoords (0 : ι → ℝ) P
  let I := volume.restrict (Ioc 0 (π / 2))
  let K := ∑ j, a j
  let F (z : ι → ℝ) (p : ℝ × (ι → ℝ)) := p.2 i * f (gaussianAngle m z p.2 p.1)
  let D (z : ι → ℝ) (p : ℝ × (ι → ℝ)) :=
    (p.2 i * cos p.1) • fderiv ℝ f (gaussianAngle m z p.2 p.1)
  have hK : 0 ≤ K := sum_nonneg fun j _ => (abs_nonneg _).trans (ha 0 j)
  have hf' := hf.differentiable one_ne_zero
  have hL (z : ι → ℝ) : ‖f z - f 0‖ ≤ K * ‖z‖ := by
    simpa only [sub_zero] using (convex_univ : Convex ℝ (univ : Set (ι → ℝ)))
      |>.norm_image_sub_le_of_norm_fderiv_le (C := K) (x := 0) (y := z)
        (fun x _ => hf' x) (fun x _ => opNorm_bound_of_coords (ha x)) (mem_univ _) (mem_univ _)
  have hcont (z : ι → ℝ) : Continuous (F z) := by
    simp only [F, angle_eq]
    have := hf.continuous
    fun_prop
  have hFi (z : ι → ℝ) : Integrable (F z) (I.prod ν) := by
    let C := ‖f 0‖ + K * (1 + ‖m‖ + ‖z - m‖)
    refine (((integrable_norm_polynomial P 2).const_mul C).comp_snd I).mono'
      (hcont z).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [F]
    rw [norm_mul]
    have hCn : 0 ≤ C := by dsimp [C]; positivity
    have hC : ‖f (gaussianAngle m z p.2 p.1)‖ ≤ C * (1 + ‖p.2‖) := calc
      _ ≤ ‖f (gaussianAngle m z p.2 p.1) - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
      _ ≤ K * (‖m‖ + ‖z - m‖ + ‖p.2‖) + ‖f 0‖ :=
        add_le_add ((hL _).trans (mul_le_mul_of_nonneg_left (angle_norm_le _ _ _ _) hK)) le_rfl
      _ ≤ _ := by
        have hKC : K ≤ C := by
          dsimp [C]
          have hm : 1 ≤ 1 + ‖m‖ + ‖z - m‖ := by
            linarith [norm_nonneg m, norm_nonneg (z - m)]
          simpa only [mul_one, Real.norm_eq_abs] using (mul_le_mul_of_nonneg_left hm hK).trans
            (le_add_of_nonneg_left (norm_nonneg (f 0)))
        have hh := mul_le_mul_of_nonneg_right hKC (norm_nonneg p.2)
        dsimp [C] at hh ⊢
        nlinarith
    refine (mul_le_mul ((norm_le_pi_norm p.2 i).trans (by linarith : ‖p.2‖ ≤ 1 + ‖p.2‖))
      hC (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hDc (z : ι → ℝ) : Continuous (D z) := by
    simp only [D, angle_eq]
    have := hf.continuous_fderiv one_ne_zero
    fun_prop
  have hb (z : ι → ℝ) (p : ℝ × (ι → ℝ)) : ‖D z p‖ ≤ K * |p.2 i| := by
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_comm K]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (opNorm_bound_of_coords (ha _)) (norm_nonneg _) (abs_nonneg _)
  have hi : Integrable (fun p : ℝ × (ι → ℝ) => K * |p.2 i|) (I.prod ν) :=
    ((((coord_memLp P i 1 (by simp)).integrable le_rfl).norm).const_mul K).comp_snd I
  have hDi (z : ι → ℝ) : Integrable (D z) (I.prod ν) :=
    hi.mono' (hDc z).aestronglyMeasurable (ae_of_all _ (hb z))
  have hd (z : ι → ℝ) (p : ℝ × (ι → ℝ)) : HasFDerivAt (fun z => F z p) (D z p) z := by
    have h := ((hf' _).hasFDerivAt.comp z (hasFDerivAt_angle_input m z p.2 p.1)).const_mul (p.2 i)
    refine h.congr_fderiv ?_
    ext v
    simp [D, mul_assoc]
  have hfield : (fun z => gaussianG0 P m f z i) = fun z => ∫ p, F z p ∂I.prod ν := by
    funext z
    exact (integral_prod _ (hFi z)).symm
  have hdiff (z : ι → ℝ) :
      HasFDerivAt (fun z => gaussianG0 P m f z i) (∫ p, D z p ∂I.prod ν) z := by
    rw [hfield]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Filter.Eventually.of_forall fun z => (hFi z).aestronglyMeasurable) (hFi z)
      (hDc z).aestronglyMeasurable (ae_of_all _ fun p z _ => hb z p) hi
      (ae_of_all _ fun p z _ => hd z p)
  have hcontD : Continuous (fun z => ∫ p, D z p ∂I.prod ν) := by
    refine continuous_of_dominated (fun z => (hDc z).aestronglyMeasurable)
      (fun z => ae_of_all _ (hb z)) hi (ae_of_all _ fun p => ?_)
    simp only [D, angle_eq]
    have := hf.continuous_fderiv one_ne_zero
    fun_prop
  refine ⟨contDiff_one_iff_hasFDerivAt.2 ⟨_, hcontD, hdiff⟩, fun z j => ?_⟩
  rw [coordDeriv, (hdiff z).fderiv, ContinuousLinearMap.integral_apply (hDi z)]
  have hcos : (∫ t, cos t ∂I) = 1 := by
    change (∫ t in Ioc 0 (π / 2), cos t) = 1
    rw [← intervalIntegral.integral_of_le (by positivity), integral_cos]
    simp
  have hib : Integrable (fun p : ℝ × (ι → ℝ) => cos p.1 * (a j * |p.2 i|)) (I.prod ν) :=
    (continuous_cos.intervalIntegrable 0 (π / 2)).1.mul_prod
      ((((coord_memLp P i 1 (by simp)).integrable le_rfl).norm).const_mul (a j))
  have hae : ∀ᵐ p : ℝ × (ι → ℝ) ∂I.prod ν, 0 ≤ cos p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
      (continuous_cos.measurable.comp measurable_fst))).2
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    exact ae_of_all _ fun _ => cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ p : ℝ × (ι → ℝ), cos p.1 * (a j * |p.2 i|) ∂I.prod ν := by
      refine norm_integral_le_of_norm_le hib (hae.mono fun p hp => ?_)
      simp only [D, _root_.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      calc
        _ ≤ |p.2 i| * cos p.1 * a j :=
          mul_le_mul_of_nonneg_left (ha _ j) (mul_nonneg (abs_nonneg _) hp)
        _ = _ := by ring
    _ ≤ _ := by
      rw [integral_prod_mul (fun t => cos t) (fun w : ι → ℝ => a j * |w i|),
        hcos, one_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (coord_abs_moment_le hP i)
        ((abs_nonneg _).trans (ha 0 j))

private theorem next_bound_eq (P H : Matrix ι ι ℝ) (B a : ι → ℝ) (j : ι) :
    let N : Matrix ι ι ℝ := fun j k =>
      (∑ i, H i j * |P i k|) + if j = k then ∑ i, B i * sqrt (P i i) else 0
    (∑ i, (H i j * (∑ k, |P i k| * a k) + B i * (a j * sqrt (P i i)))) =
      (N *ᵥ a) j := by
  intro N
  classical
  simp only [mulVec, dotProduct, N, add_mul, sum_add_distrib, sum_mul]
  have hdiag : (∑ k, (if j = k then ∑ i, B i * sqrt (P i i) else 0) * a k) =
      (∑ i, B i * sqrt (P i i)) * a j := by
    rw [sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  rw [hdiag, sum_comm (f := fun k i => H i j * |P i k| * a k), sum_mul]
  congr 1
  · exact sum_congr rfl fun i _ => by simp only [mul_sum, mul_assoc]
  · exact sum_congr rfl fun i _ => by ring

private theorem leading_bound {P : Matrix ι ι ℝ} (hP : P.PosDef) (m : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {a : ι → ℝ}
    (ha : ∀ x j, |coordDeriv j f x| ≤ a j) (z : ι → ℝ) (i : ι) :
    |gaussianG0 P m f z i| ≤ ∑ j, |P i j| * a j := by
  simpa using GaussianInverseEnvelope.proof P m f a 0 hP hf
    (fun j => (abs_nonneg _).trans (ha 0 j)) (by simp) (by simpa using ha) z i

private theorem next_envelope {P : Matrix ι ι ℝ} (hP : P.PosDef) (m : ι → ℝ)
    {W f : (ι → ℝ) → ℝ} (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 1 f)
    {B a : ι → ℝ} {H : Matrix ι ι ℝ}
    (hB : ∀ x i, |coordDeriv i W x| ≤ B i)
    (hH : ∀ x i j, |coordDeriv j (coordDeriv i W) x| ≤ H i j)
    (ha : ∀ x j, |coordDeriv j f x| ≤ a j) :
    let Tf := fun x => -(∑ i, coordDeriv i W x * gaussianG0 P m f x i)
    let N : Matrix ι ι ℝ := fun j k =>
      (∑ i, H i j * |P i k|) + if j = k then ∑ i, B i * sqrt (P i i) else 0
    ContDiff ℝ 1 Tf ∧ ∀ x j, |coordDeriv j Tf x| ≤ (N *ᵥ a) j := by
  intro Tf N
  have hW' (i : ι) : ContDiff ℝ 1 (coordDeriv i W) :=
    (hW.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hg (i : ι) := field_derivative hP.posSemidef m hf ha i
  have hp (i : ι) : ContDiff ℝ 1 (fun x => coordDeriv i W x * gaussianG0 P m f x i) :=
    (hW' i).mul (hg i).1
  have hs : ContDiff ℝ 1 (fun x => ∑ i, coordDeriv i W x * gaussianG0 P m f x i) :=
    ContDiff.sum fun i _ => hp i
  refine ⟨hs.neg, fun x j => ?_⟩
  have he : coordDeriv j Tf x =
      -(∑ i, (coordDeriv j (coordDeriv i W) x * gaussianG0 P m f x i +
        coordDeriv i W x * coordDeriv j (fun z => gaussianG0 P m f z i) x)) := by
    change (fderiv ℝ (-(fun x => ∑ i, coordDeriv i W x * gaussianG0 P m f x i)) x)
      (Pi.single j 1) = _
    rw [fderiv_neg, fderiv_fun_sum (fun i _ => (hp i).differentiable one_ne_zero x)]
    simp only [_root_.neg_apply, _root_.sum_apply]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul ((hW' i).differentiable one_ne_zero x)
      ((hg i).1.differentiable one_ne_zero x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, coordDeriv]
    ring
  rw [he, abs_neg, ← next_bound_eq P H B a j, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hH x i j) (leading_bound hP m hf ha x i) (abs_nonneg _)
      ((abs_nonneg _).trans (hH x i j))
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hB x i) ((hg i).2 x j) (abs_nonneg _)
      ((abs_nonneg _).trans (hB x i))

end GaussianInverse

open GaussianInverse

theorem GaussianNeumannEnvelope.proof : GaussianNeumannEnvelope.Stmt := by
  intro ι _ _ P m W f a B H hP hW hf hB hH ha G T N h
  have hstep : ContDiff ℝ 1 (T^[h] f) ∧
      ∀ z j, |coordDeriv j (T^[h] f) z| ≤ ((N ^ h) *ᵥ a) j := by
    induction h with
    | zero => simpa using And.intro hf ha
    | succ h ih =>
      obtain ⟨hc, hb⟩ := next_envelope hP m hW ih.1 hB hH ih.2
      rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec]
      exact ⟨hc, hb⟩
  exact ⟨hstep.1, hstep.2, leading_bound hP m hstep.1 hstep.2⟩

end SigmaModel.Bg

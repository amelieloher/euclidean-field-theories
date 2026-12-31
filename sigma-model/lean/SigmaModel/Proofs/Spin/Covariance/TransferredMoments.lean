module

public import SigmaModel.Proofs.Spin.Covariance.ExpectationTransfer
public import SigmaModel.Proofs.Spin.Covariance.AssemblyBounds
public import SigmaModel.Proofs.Spin.Covariance.Compare

/-! L3673–L3676. The transferred first moments and product moment suffice
for expected covariance. Measurability is supplied by the transfer itself. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-- A scalar covariance is compared with a family of transferred moment
values, including the convention that all three values vanish off the good set. -/
theorem expected_covariance_moments {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : Kernel X Y) [IsMarkovKernel π]
    (f g : Y → ℝ) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ y, |f y| ≤ A ∧ |g y| ≤ A)
    (Q R S : X → ℝ) (hQ : StronglyMeasurable Q) (hR : StronglyMeasurable R)
    (hS : StronglyMeasurable S) (hbound : ∀ x, |Q x| ≤ A ∧ |R x| ≤ A ∧ |S x| ≤ A^2)
    (e₁ e₂ e₃ : ℝ)
    (h₁ : (∫ x, |(∫ y, f y ∂π x)-Q x| ∂μ) ≤ e₁)
    (h₂ : (∫ x, |(∫ y, g y ∂π x)-R x| ∂μ) ≤ e₂)
    (h₃ : (∫ x, |(∫ y, f y*g y ∂π x)-S x| ∂μ) ≤ e₃) :
    |(∫ x, spinContractedCovariance (π x) f g ∂μ) -
      (∫ x, S x-Q x*R x ∂μ)| ≤ e₃+A*(e₁+e₂) := by
  have hfi (x) : Integrable f (π x) := (integrable_const A).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun y => (hb y).1)
  have hgi (x) : Integrable g (π x) := (integrable_const A).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun y => (hb y).2)
  have hfg (x) : Integrable (fun y => f y*g y) (π x) :=
    (integrable_const (A^2)).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_mul,pow_two]
      exact mul_le_mul (hb y).1 (hb y).2 (abs_nonneg _) hA)
  let a := fun x => ∫ y, f y ∂π x
  let b := fun x => ∫ y, g y ∂π x
  let c := fun x => ∫ y, f y*g y ∂π x
  have ha (x) : |a x| ≤ A := abs_integral_le_integral_abs.trans
    ((integral_mono (hfi x).abs (integrable_const A) (fun y => (hb y).1)).trans_eq (by simp))
  have hb' (x) : |b x| ≤ A := abs_integral_le_integral_abs.trans
    ((integral_mono (hgi x).abs (integrable_const A) (fun y => (hb y).2)).trans_eq (by simp))
  have hc (x) : |c x| ≤ A^2 := abs_integral_le_integral_abs.trans
    ((integral_mono (hfg x).abs (integrable_const (A^2)) (fun y => by
      rw [abs_mul,pow_two]
      exact mul_le_mul (hb y).1 (hb y).2 (abs_nonneg _) hA)).trans_eq (by simp))
  have hcov : (fun x => spinContractedCovariance (π x) f g) = fun x => c x-a x*b x :=
    funext fun x => scalar_covariance_eq (π x) f g (hfi x) (hgi x) (hfg x)
  have hi := conditional_covariance_integrable μ π f g A hA hf hg hb
  have hi' : Integrable (fun x => S x-Q x*R x) μ := by
    refine (integrable_const (2*A^2)).mono' (hS.sub (hQ.mul hR)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_mul (hbound x).1 (hbound x).2.1 (abs_nonneg _) hA
    nlinarith only [h,(hbound x).2.2]
  have hI {u v : X → ℝ} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
      {D : ℝ} (hD : ∀ x, |u x| ≤ D ∧ |v x| ≤ D) :
      Integrable (fun x => |u x-v x|) μ := by
    refine (integrable_const (2*D)).mono'
      (continuous_abs.comp_stronglyMeasurable (hu.sub hv)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (by linarith [(hD x).1,(hD x).2])
  have h₁i := hI hf.integral_kernel hQ (fun x => ⟨ha x,(hbound x).1⟩)
  have h₂i := hI hg.integral_kernel hR (fun x => ⟨hb' x,(hbound x).2.1⟩)
  have h₃i := hI (hf.mul hg).integral_kernel hS (fun x => ⟨hc x,(hbound x).2.2⟩)
  rw [← integral_sub hi hi']
  simp_rw [congrFun hcov]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (by simpa only [Pi.sub_apply,congrFun hcov] using (hi.sub hi').abs)
    (h₃i.add ((h₁i.add h₂i).const_mul A)) (fun x => ?_)).trans ?_
  · change |c x-a x*b x-(S x-Q x*R x)| ≤ |c x-S x|+A*(|a x-Q x|+|b x-R x|)
    rw [show c x-a x*b x-(S x-Q x*R x) =
      (c x-S x)-((a x-Q x)*b x+Q x*(b x-R x)) by ring]
    refine (abs_sub _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
    rw [abs_mul,abs_mul,mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hb' x) (abs_nonneg _)).trans_eq (by ring))
      (mul_le_mul_of_nonneg_right (hbound x).1 (abs_nonneg _))
  · change Integrable (fun x => |a x-Q x|) μ at h₁i
    change Integrable (fun x => |b x-R x|) μ at h₂i
    change Integrable (fun x => |c x-S x|) μ at h₃i
    change (∫ x, |c x-S x|+A*(|a x-Q x|+|b x-R x|) ∂μ) ≤ _
    have hsum : Integrable (fun x => |a x-Q x|+|b x-R x|) μ := h₁i.add h₂i
    rw [integral_add h₃i (hsum.const_mul A),integral_const_mul,integral_add h₁i h₂i]
    exact add_le_add h₃ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA)

end SigmaModel.SpinCovarianceProof

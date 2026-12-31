module

public import SigmaModel.Proofs.Spin.Covariance.WeakCovariance
public import SigmaModel.Proofs.Spin.Covariance.Compare
public import SigmaModel.Proofs.Tools.History.Jensen

/-!
# Integrated conditional covariance transfer

L3673–L3676 and L3708–L3715. The probability kernel is the reverse
Bayes law, and the residual is integrated against the joint law.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory

/-- The expected scalar conditional covariance is bounded by a derivative
majorant and the absolute residual of the transferred field. -/
theorem conditional_weak_covariance_le {S X : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : Kernel X (Config S n))
    [IsMarkovKernel π] (f : Config S n → ℝ)
    (G : (S → Amb n) → ℝ) (hG : SpinCOne G)
    (A B : ℝ) (hAi : 0 ≤ A) (hb : ∀ q, |f q| ≤ A)
    (hGbound : ∀ q : Config S n, |G (Bg.ambientConfig q)| ≤ B)
    (hfm : StronglyMeasurable f)
    (hGm : StronglyMeasurable (fun q : Config S n => G (Bg.ambientConfig q)))
    (a : X → ℝ) (err : X × Config S n → ℝ) (U : X × Config S n → S → Amb n)
    (he : Integrable err (μ ⊗ₘ π))
    (hw : ∀ V, SpinWeakDivergence (π V) (fun q => U (V,q))
      (fun q => f q - a V - err (V,q)))
    (d : X × Config S n → ℝ) (hd : Integrable d (μ ⊗ₘ π))
    (hderiv : ∀ V q, (∑ y, ‖U (V,q) y‖ * (spinSiteDeriv G q y).toReal) ≤ d (V,q)) :
    |∫ V, spinContractedCovariance (π V) f (fun q => G (Bg.ambientConfig q)) ∂μ| ≤
      (∫ z, d z ∂(μ ⊗ₘ π)) + 2 * B * (∫ z, |err z| ∂(μ ⊗ₘ π)) := by
  let g := fun q : Config S n => G (Bg.ambientConfig q)
  let fm := fun V => ∫ q, f q ∂π V
  let gm := fun V => ∫ q, g q ∂π V
  let cov := fun V => spinContractedCovariance (π V) f g
  have hfi (V : X) : Integrable f (π V) :=
    (integrable_const A).mono' hfm.aestronglyMeasurable (ae_of_all _ hb)
  have hgi (V : X) : Integrable g (π V) :=
    (integrable_const B).mono' hGm.aestronglyMeasurable (ae_of_all _ hGbound)
  have hfgi (V : X) : Integrable (fun q => f q * g q) (π V) := by
    refine (integrable_const (A * B)).mono' (hfm.mul hGm).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb q) (hGbound q) (abs_nonneg _) hAi
  have hfM (V : X) : |fm V| ≤ A := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono (hfi V).abs (integrable_const A) hb
  have hgM (V : X) : |gm V| ≤ B := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono (hgi V).abs (integrable_const B) hGbound
  have hprod (V : X) : |∫ q, f q * g q ∂π V| ≤ A * B := by
    refine abs_integral_le_integral_abs.trans ?_
    exact (integral_mono (hfgi V).abs (integrable_const (A * B)) (fun q => by
      rw [abs_mul]
      exact mul_le_mul (hb q) (hGbound q) (abs_nonneg _) hAi)).trans_eq (by simp)
  have hcov (V : X) : cov V = (∫ q, f q * g q ∂π V) - fm V * gm V :=
    scalar_covariance_eq (π V) f g (hfi V) (hgi V) (hfgi V)
  have hm : StronglyMeasurable cov := by
    simp_rw [show cov = fun V => (∫ q, f q * g q ∂π V) - fm V * gm V from funext hcov]
    exact ((hfm.mul hGm).integral_kernel).sub
      (hfm.integral_kernel.mul hGm.integral_kernel)
  have hi : Integrable cov μ := by
    refine (integrable_const (2 * A * B)).mono' hm.aestronglyMeasurable (ae_of_all _ fun V => ?_)
    rw [Real.norm_eq_abs, hcov]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [hprod V, mul_le_mul (hfM V) (hgM V) (abs_nonneg _) hAi]
  refine abs_integral_le_integral_abs.trans ?_
  obtain ⟨hdsec,hde⟩ := Tools.compProd_integrable_mean μ π d hd
  obtain ⟨hesec,_⟩ := Tools.compProd_integrable_mean μ π err he
  obtain ⟨_,hee⟩ := Tools.compProd_integrable_mean μ π (fun z => |err z|) he.abs
  have hpoint : ∀ᵐ V ∂μ, |cov V| ≤
      (∫ q, d (V,q) ∂π V) + 2 * B * (∫ q, |err (V,q)| ∂π V) := by
    filter_upwards [hdsec, hesec] with V hV hE
    exact weak_covariance_le (π V) f (fun q => err (V,q)) (a V) (fun q => U (V,q))
      G hG B hGbound hGm hE (hw V) (fun q => d (V,q)) hV (hderiv V)
  have hh := integral_mono_ae hi.abs (hde.add (hee.const_mul (2 * B))) hpoint
  change (∫ V, |cov V| ∂μ) ≤
    ∫ V, (∫ q, d (V,q) ∂π V) + 2 * B * (∫ q, |err (V,q)| ∂π V) ∂μ at hh
  rw [integral_add hde (hee.const_mul (2 * B)), integral_const_mul,
    ← Measure.integral_compProd hd, ← Measure.integral_compProd he.abs] at hh
  exact hh

/-- A deterministic field envelope and integrated derivative majorants
give the spatial weak-covariance estimate used in L3714. -/
theorem conditional_weak_covariance_weighted {S X : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : Kernel X (Config S n))
    [IsMarkovKernel π] (f : Config S n → ℝ) (G : (S → Amb n) → ℝ) (hG : SpinCOne G)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ q, |f q| ≤ A) (hGbound : ∀ q : Config S n, |G (Bg.ambientConfig q)| ≤ B)
    (hfm : StronglyMeasurable f)
    (hGm : StronglyMeasurable (fun q : Config S n => G (Bg.ambientConfig q)))
    (a : X → ℝ) (err : X × Config S n → ℝ) (U : X × Config S n → S → Amb n)
    (he : Integrable err (μ ⊗ₘ π))
    (hw : ∀ V, SpinWeakDivergence (π V) (fun q => U (V,q))
      (fun q => f q - a V - err (V,q)))
    (u v : S → ℝ) (d : S → Config S n → ℝ)
    (hu : ∀ y, 0 ≤ u y) (hu' : ∀ V q y, ‖U (V,q) y‖ ≤ u y)
    (hd : ∀ y q, (spinSiteDeriv G q y).toReal ≤ d y q)
    (hdi : ∀ y, Integrable (fun z : X × Config S n => d y z.2) (μ ⊗ₘ π))
    (hdm : ∀ y, (∫ z : X × Config S n, d y z.2 ∂(μ ⊗ₘ π)) ≤ v y)
    (ε : ℝ) (he₁ : (∫ z, |err z| ∂(μ ⊗ₘ π)) ≤ ε) :
    |∫ V, spinContractedCovariance (π V) f (fun q => G (Bg.ambientConfig q)) ∂μ| ≤
      (∑ y, u y * v y) + 2 * B * ε := by
  let D := fun z : X × Config S n => ∑ y, u y * d y z.2
  have hD : Integrable D (μ ⊗ₘ π) :=
    integrable_finsetSum _ fun y _ => (hdi y).const_mul _
  have hD' (V : X) (q : Config S n) :
      (∑ y, ‖U (V,q) y‖ * (spinSiteDeriv G q y).toReal) ≤ D (V,q) := by
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul (hu' V q y) (hd y q) ENNReal.toReal_nonneg (hu y)
  have h := conditional_weak_covariance_le μ π f G hG A B hA hb hGbound hfm hGm
    a err U he hw D hD hD'
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left he₁ (by positivity)))
  dsimp [D]
  rw [integral_finsetSum _ (fun y _ => (hdi y).const_mul _)]
  simp_rw [integral_const_mul]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hdm y) (hu y)

end SigmaModel.SpinCovarianceProof

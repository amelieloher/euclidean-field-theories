module

public import SigmaModel.Statements.Spin.CovarianceExpansion
public import SigmaModel.Proofs.Spin.WeakDivergence.Site
public import SigmaModel.Proofs.Spin.Prediction.Defect

/-!
# Conditional covariance from weak divergence

The centered weak identity used at L3700–L3715. The argument applies to
any probability law on a finite spin product.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory
open scoped RealInnerProductSpace

/-- The weak identity paired with a centered scalar test. -/
theorem weak_covariance_identity {S : Type} [Fintype S] {n : ℕ}
    (μ : Measure (Config S n)) [IsProbabilityMeasure μ]
    (f err : Config S n → ℝ) (a : ℝ) (U : Config S n → S → Amb n)
    (G : (S → Amb n) → ℝ) (hG : SpinCOne G)
    (hGint : Integrable (fun q => G (Bg.ambientConfig q)) μ)
    (h : SpinWeakDivergence μ U (fun q => f q - a - err q)) :
    let g := fun q : Config S n => G (Bg.ambientConfig q)
    let m := ∫ q, g q ∂μ
    Integrable (fun q => err q * (g q - m)) μ →
    spinContractedCovariance μ f g =
      (∫ q, fderiv ℝ G (Bg.ambientConfig q) (U q) ∂μ) +
        (∫ q, err q * (g q - m) ∂μ) := by
  intro g m hei
  obtain ⟨V, hV, hGV, hmem⟩ := hG
  let H := fun v => G v - m
  have hH : SpinCOne H := ⟨V, hV, hGV.sub contDiffOn_const, hmem⟩
  obtain ⟨hd, ht, hw⟩ := h.2.2.2 H hH
  have hdiff (q : Config S n) :
      fderiv ℝ H (Bg.ambientConfig q) = fderiv ℝ G (Bg.ambientConfig q) := by
    have hGd := (hGV.contDiffAt (hV.mem_nhds (hmem q))).differentiableAt (by norm_num)
    exact (hGd.hasFDerivAt.sub_const m).fderiv
  simp only [hdiff] at hd hw
  have hm : (∫ q, g q - m ∂μ) = 0 := by
    rw [integral_sub hGint (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self _
  let F := ∫ q, f q ∂μ
  have hc : Integrable (fun q => (a - F) * (g q - m)) μ :=
    (hGint.sub (integrable_const m)).const_mul _
  have heq (q : Config S n) :
      (f q - F) * (g q - m) =
        (f q - a - err q) * H (Bg.ambientConfig q) +
          err q * (g q - m) + (a - F) * (g q - m) := by
    dsimp [H, g]
    ring
  unfold spinContractedCovariance
  change (∫ q, inner ℝ (f q - F) (g q - m) ∂μ) = _
  simp only [Real.inner_apply]
  simp_rw [heq]
  have hi : Integrable (fun q => (f q - a - err q) * H (Bg.ambientConfig q) +
      err q * (g q - m)) μ := ht.add hei
  rw [integral_add hi hc, integral_add ht hei, integral_const_mul, hm, mul_zero,
    add_zero, ← hw]

/-- A bounded scalar test has a covariance controlled by the weak field and error. -/
theorem weak_covariance_le {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
    (μ : Measure (Config S n)) [IsProbabilityMeasure μ]
    (f err : Config S n → ℝ) (a : ℝ) (U : Config S n → S → Amb n)
    (G : (S → Amb n) → ℝ) (hG : SpinCOne G)
    (T : ℝ) (hbound : ∀ q : Config S n, |G (Bg.ambientConfig q)| ≤ T)
    (hGm : StronglyMeasurable (fun q : Config S n => G (Bg.ambientConfig q)))
    (he : Integrable err μ)
    (h : SpinWeakDivergence μ U (fun q => f q - a - err q))
    (d : Config S n → ℝ) (hd : Integrable d μ)
    (hderiv : ∀ q, (∑ y, ‖U q y‖ * (spinSiteDeriv G q y).toReal) ≤ d q) :
    |spinContractedCovariance μ f (fun q => G (Bg.ambientConfig q))| ≤
      (∫ q, d q ∂μ) + 2 * T * (∫ q, |err q| ∂μ) := by
  let g := fun q : Config S n => G (Bg.ambientConfig q)
  let m := ∫ q, g q ∂μ
  have hg : Integrable g μ := (integrable_const T).mono' hGm.aestronglyMeasurable
    (ae_of_all _ fun q => hbound q)
  have hm : |m| ≤ T := by
    calc
      |m| ≤ ∫ q, |g q| ∂μ := abs_integral_le_integral_abs
      _ ≤ T := by
        simpa using integral_mono hg.abs (integrable_const T) hbound
  have hgm (q : Config S n) : |g q - m| ≤ 2 * T := by
    linarith [(abs_sub _ _).trans (add_le_add (hbound q) hm)]
  have hprod (q : Config S n) : |err q * (g q - m)| ≤ 2 * T * |err q| := by
    rw [abs_mul, mul_comm (2 * T)]
    exact mul_le_mul_of_nonneg_left (hgm q) (abs_nonneg _)
  have hei : Integrable (fun q => err q * (g q - m)) μ :=
    (he.abs.const_mul (2 * T)).mono'
      (he.aestronglyMeasurable.mul (hg.sub (integrable_const m)).aestronglyMeasurable)
      (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hprod q)
  have hh := weak_covariance_identity μ f err a U G hG hg h hei
  change spinContractedCovariance μ f g =
    (∫ q, fderiv ℝ G (Bg.ambientConfig q) (U q) ∂μ) +
      (∫ q, err q * (g q - m) ∂μ) at hh
  have hgd := (h.2.2.2 G hG).1
  rw [hh]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_integral_le_integral_abs).trans ?_
    apply integral_mono hgd.abs hd
    intro q
    exact (SpinWeakDivergenceProof.tangent_differential_le G q (U q)
      (h.2.2.1 q)).trans (hderiv q)
  · refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    exact integral_mono hei.abs (he.abs.const_mul _) hprod

end SigmaModel.SpinCovarianceProof

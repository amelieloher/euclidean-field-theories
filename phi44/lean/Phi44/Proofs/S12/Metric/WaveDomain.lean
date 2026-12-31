module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S12.Metric.MeanSymbol
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Moment hypotheses for the wave computation

The coordinate moments in (S3) justify the use of (S4) in paper lines
3988–3990. The score grows at most linearly, the Hessian is bounded,
and the Wick-cube observable is polynomial of degree three.
-/

open Filter MeasureTheory Finset
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

private theorem metric_score_derivative_bound {H : TorusField N → ℝ}
    (hH : HasBoundedHigherDerivs H) (i : TorusSite N) :
    ∃ B ≥ 0, ContDiff ℝ 1 (sitePartial i H) ∧ ∀ x, ‖fderiv ℝ (sitePartial i H) x‖ ≤ B := by
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : TorusField N)
  have hc : ContDiff ℝ 1 (fderiv ℝ H) := hH.contDiff.fderiv_right (by simp)
  have hD : ContDiff ℝ 1 (sitePartial i H) := L.contDiff.comp hc
  obtain ⟨K, hK⟩ := hH.bounded 2 le_rfl
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨‖L‖ * K, mul_nonneg L.opNorm_nonneg hK₀, hD, fun x => ?_⟩
  have h := L.hasFDerivAt.comp x (hc.differentiable (by norm_num) x).hasFDerivAt
  change HasFDerivAt (sitePartial i H) _ x at h
  rw [h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ L.opNorm_nonneg)
  rw [← norm_iteratedFDeriv_one (fderiv ℝ H), norm_iteratedFDeriv_fderiv]
  exact hK x

private theorem metric_memLp_of_linear_growth [IsFiniteMeasure μ] {F : TorusField N → ℝ}
    (hfield : ∀ i, MemLp (fun x => x i) 2 μ) (hc : Continuous F)
    {A B : ℝ} (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ A + B * ‖x‖) : MemLp F 2 μ := by
  let G := fun x : TorusField N => ∑ j, ‖x j‖
  have hv : MemLp G 2 μ := memLp_finsetSum (univ : Finset (TorusSite N)) fun j _ => (hfield j).norm
  have hA : MemLp (fun _ : TorusField N => A) 2 μ := memLp_const _
  have hh : MemLp (fun x : TorusField N => A + B * G x) 2 μ := hA.add (hv.const_mul B)
  refine hh.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hx : ‖x‖ ≤ G x :=
    (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).mpr fun j =>
      single_le_sum (fun k _ => norm_nonneg (x k)) (mem_univ j)
  exact (hF x).trans (add_le_add_right (mul_le_mul_of_nonneg_left hx hB) A)

private theorem metric_linear_of_bounded_deriv {F : TorusField N → ℝ} {B : ℝ}
    (hD : Differentiable ℝ F) (hBnd : ∀ x, ‖fderiv ℝ F x‖ ≤ B) (x : TorusField N) :
    ‖F x‖ ≤ ‖F 0‖ + B * ‖x‖ := by
  have hlip : ‖F x - F 0‖ ≤ B * ‖x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun z _ => hD z) (fun z _ => hBnd z)
      (convex_univ (𝕜 := ℝ) (E := TorusField N)) (Set.mem_univ (0 : TorusField N)) (Set.mem_univ x)
    rwa [sub_zero] at h
  calc
    _ ≤ ‖F x - F 0‖ + ‖F 0‖ := by simpa only [sub_add_cancel] using norm_add_le (F x - F 0) (F 0)
    _ ≤ _ := by rw [add_comm]; exact add_le_add_right hlip _

private theorem metric_score_memLp [IsFiniteMeasure μ] {H : TorusField N → ℝ}
    (hH : HasBoundedHigherDerivs H) (hfield : ∀ i, MemLp (fun x => x i) 2 μ) (i : TorusSite N) :
    MemLp (sitePartial i H) 2 μ := by
  obtain ⟨B, hB, hD, hBnd⟩ := metric_score_derivative_bound hH i
  exact metric_memLp_of_linear_growth hfield hD.continuous hB
    (metric_linear_of_bounded_deriv (hD.differentiable (by norm_num)) hBnd)

private theorem metric_hessian_integrable [IsFiniteMeasure μ] {H : TorusField N → ℝ}
    (hH : HasBoundedHigherDerivs H) (i j : TorusSite N) :
    Integrable (fun x => hessian H x i j) μ := by
  let e : Fin 2 → TorusField N := fun k => Pi.single (![i, j] k) 1
  obtain ⟨K, hK⟩ := hH.bounded 2 le_rfl
  have hcont : Continuous fun x => hessian H x i j := by
    change Continuous (fun x => iteratedFDeriv ℝ 2 H x e)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => TorusField N) ℝ e).continuous.comp
      (hH.contDiff.continuous_iteratedFDeriv (m := 2) (by simp))
  refine (integrable_const (K * ∏ k, ‖e k‖)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖iteratedFDeriv ℝ 2 H x e‖ ≤ _
  exact ((iteratedFDeriv ℝ 2 H x).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (hK x) (prod_nonneg fun k _ => norm_nonneg (e k)))

private theorem metric_wick_memLp [IsFiniteMeasure μ] {b : ℕ} [NeZero b]
    (hfield : ∀ i, MemLp (fun x => x i) 6 μ) (j : ℕ) (ν t : ℝ) (p : TorusSite N) :
    MemLp (wickCube b j N ν t p) 2 μ := by
  let J := condMean b 0 j N ν t
  let a := fun x (φ : TorusField N) => (J *ᵥ φ) x
  have ha (x) : MemLp (a x) 6 μ := by
    change MemLp (fun φ => ∑ y, J x y * φ y) 6 μ
    exact memLp_finsetSum _ fun y _ => (hfield y).const_mul _
  have ha3 (x) : MemLp (fun φ => a x φ ^ 3) 2 μ := by
    have h := (ha x).norm_rpow_div (3 : ℝ≥0∞)
    have hdiv : (6 : ℝ≥0∞) / 3 = 2 := by
      rw [← show (2 : ℝ≥0∞) * 3 = 6 by norm_num]
      exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
    rw [hdiv, ENNReal.toReal_ofNat] at h
    refine h.congr_norm ((ha x).aestronglyMeasurable.pow 3) (Eventually.of_forall fun φ => ?_)
    change ‖‖a x φ‖ ^ (3 : ℝ)‖ = ‖a x φ ^ 3‖
    simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow,
      Real.norm_of_nonneg (norm_nonneg _)]
  unfold wickCube
  exact memLp_finsetSum _ fun x _ => memLp_finsetSum _ fun y _ =>
    ((ha3 x).sub (((ha x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)).const_mul _)).ofReal.const_mul _

/-- Domain and moment hypotheses for the mean Hessian estimate at one
level. All of these follow from bounded higher derivatives and the
sixth coordinate moments in (S3). -/
public theorem metric_wave_domain [IsFiniteMeasure μ] {b : ℕ} [NeZero b]
    {H : TorusField N → ℝ} (hH : HasBoundedHigherDerivs H)
    (hfield : ∀ i, MemLp (fun x => x i) 6 μ) (j : ℕ) (ν t : ℝ) :
    (∀ i, MemLp (fun x => x i) 2 μ) ∧ (∀ i, MemLp (sitePartial i H) 2 μ) ∧
    (∀ i k, Integrable (fun x => hessian H x i k) μ) ∧
    (∀ p, MemLp (wickCube b j N ν t p) 2 μ) := by
  have hfield₂ (i : TorusSite N) := (hfield i).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)
  exact ⟨hfield₂, metric_score_memLp hH hfield₂, metric_hessian_integrable hH, metric_wick_memLp hfield j ν t⟩

/-- Line 3918 at a level whose law satisfies the sixth-moment part of
(S3) and whose waves satisfy (S4). -/
public theorem metric_level_mean_hessian_form (hAlias : GaussianReference.alias.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] (hb : 3 ≤ b) (hodd : Odd b) (hQ : Even Q)
    {mass g C : ℝ} (hC : 0 ≤ C) {n j : ℕ} (hj : j ≤ n)
    (hMom : SubGaussianMoments b Q M C mass g n) {ν t gj : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hgj : 0 ≤ gj) (hgj₁ : gj ≤ 1) :
    let N := levelSide Q b M j
    let H := flowEnergy b Q M mass g j
    let μ := levelLaw b Q M mass g j
    let W := wickCube b j N ν t
    IsRegularEnergy H → HasGibbsDensity H →
    (∀ p : TorusSite N,
      MemLp (wave p) 2 μ ∧ 0 < sqNorm μ (wave p) ∧
        sqNorm μ (perpPart μ (wave p) (fun φ => generator H (wave p) φ +
          ((ν ^ 2 * gj : ℝ) : ℂ) * W p φ)) ≤ ENNReal.ofReal ((C * gj ^ 2) ^ 2) ∧
        ‖(((sqNorm μ (wave p)).toReal)⁻¹ : ℂ) - (convSymbol (refCov b j N ν t) p)⁻¹‖ ≤ C * gj ^ 2 ∧
        sqNorm μ (perpPart μ (wave p) (W p)) ≤ ENNReal.ofReal (C ^ 2)) →
    ∀ v : TorusField N,
      |v ⬝ᵥ ((Matrix.of (fun x y => ∫ φ, hessian H φ x y ∂μ) - (refCov b j N ν t)⁻¹) *ᵥ v)| ≤
        ((C + (5 * C) ^ 2) * gj ^ 2) * ∑ x, v x ^ 2 := by
  intro N H μ W hH hD hS v
  have : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have heven : Even N := hQ.mul_right _
  have hfield (i : TorusSite N) : MemLp (fun x : TorusField N => x i) 6 μ := by
    have hm : AEStronglyMeasurable (fun x : TorusField N => x i) μ := (continuous_apply i).aestronglyMeasurable
    have hh : eLpNorm (fun x : TorusField N => x i) 6 μ < (∞ : ℝ≥0∞) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm, ENNReal.toReal_ofNat]
      exact ((hMom 6 (by norm_num)).1 j hj i).trans_lt ENNReal.ofReal_lt_top
    exact hh
  obtain ⟨hi, hscore, hHess, hW⟩ := metric_wave_domain (b := b) (H := H) ⟨hH.1, hH.2.2.2⟩ hfield j ν t
  refine metric_mean_hessian_form hAlias hb hodd heven j hν ht hgj hgj₁ hC hH hD hi hscore hHess W ?_ v
  intro p
  obtain ⟨hp, hpos, hm, hv, hw⟩ := hS p
  have hfin : sqNorm μ (wave p) < (∞ : ℝ≥0∞) := by
    have h := hp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hp.aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
    change (sqNorm μ (wave p)) ^ (1 / 2 : ℝ) < (∞ : ℝ≥0∞) at h
    contrapose! h
    rw [top_le_iff.mp h, ENNReal.top_rpow_of_pos (by norm_num)]
  exact ⟨hp, hW p, ENNReal.toReal_pos hpos.ne' hfin.ne, hv, hm, hw⟩

end Phi44.Proofs

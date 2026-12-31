module

public import KPZ.Statements.Sec05.Gauss
import KPZ.Proofs.Sec05.Gauss.JetTransfer
import KPZ.Proofs.Sec05.Gauss.ScaledForm
import KPZ.Proofs.Sec05.Gauss.Scaling
import KPZ.Proofs.Sec05.Gauss.FormTests
import KPZ.Proofs.Sec05.Gauss.BoundedFactors

/-!
Lemma 5.5, the upper bound for the Gaussian form with pair potentials.
The compact-test estimate in scaled configuration space transfers by the
Euclidean Gaussian law and extends by continuity in the jet norm.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ContDiff Topology

namespace KPZ

private theorem gauss_smooth_transfer {n : ℕ} {V : GaussianConfigSpace n → ℝ}
    (hV : Continuous V) {Q : ℝ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hScaled : ∀ F : GaussianConfigSpace n → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      -(∫ x, (‖gradient F x‖ ^ 2 - 2 * V x * F x ^ 2) ∂stdGaussian (GaussianConfigSpace n)) ≤
        Q * ∫ x, F x ^ 2 ∂stdGaussian (GaussianConfigSpace n)) :
    (∫ Y, (2 * V (toLp 2 Y) * f Y ^ 2 - gradSq f Y) ∂stdGaussianConfig n) ≤
      Q * ∫ Y, f Y ^ 2 ∂stdGaussianConfig n := by
  let X := GaussianConfigSpace n
  let L : X ≃L[ℝ] (Fin n → Plane) := PiLp.continuousLinearEquiv 2 ℝ _
  let F (x : X) := f (ofLp x)
  have hF : ContDiff ℝ 1 F := ((contDiff_infty.mp hf) 1).comp L.contDiff
  have hc : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport f) from hfc).image L.symm.continuous) ?_
    intro x hx
    exact ⟨L x, subset_tsupport f hx, L.symm_apply_apply x⟩
  let G (x : X) := ‖gradient F x‖ ^ 2 - 2 * V x * F x ^ 2
  have hG : Continuous G := ((gauss_gradient_continuous hF).norm.pow 2).sub
    ((continuous_const.mul hV).mul (hF.continuous.pow 2))
  have hTo : Measurable (@toLp 2 (Fin n → Plane)) := by fun_prop
  have h1 : (∫ x, G x ∂stdGaussian X) = ∫ Y, G (toLp 2 Y) ∂stdGaussianConfig n := by
    rw [← gauss_config_toLp n]
    exact integral_map hTo.aemeasurable hG.aestronglyMeasurable
  have h2 : (∫ x, F x ^ 2 ∂stdGaussian X) = ∫ Y, f Y ^ 2 ∂stdGaussianConfig n := by
    rw [← gauss_config_toLp n]
    exact integral_map hTo.aemeasurable (hF.continuous.pow 2).aestronglyMeasurable
  have he (Y : Fin n → Plane) : -G (toLp 2 Y) = 2 * V (toLp 2 Y) * f Y ^ 2 - gradSq f Y := by
    have hg := gauss_config_gradient_sq (hf.differentiable (by simp)) (toLp 2 Y)
    rw [gauss_gradSq_eq_coords (hf.differentiable (by simp))]
    change (∑ i, ‖gradient (fun y => f (Function.update Y i y)) (Y i)‖ ^ 2) =
      ‖gradient F (toLp 2 Y)‖ ^ 2 at hg
    change -(‖gradient F (toLp 2 Y)‖ ^ 2 - 2 * V (toLp 2 Y) * f Y ^ 2) =
      2 * V (toLp 2 Y) * f Y ^ 2 - ∑ i, ‖gradient (fun y => f (Function.update Y i y)) (Y i)‖ ^ 2
    rw [hg]
    ring
  have H := hScaled F hF hc
  change -(∫ x, G x ∂stdGaussian X) ≤ Q * ∫ x, F x ^ 2 ∂stdGaussian X at H
  rw [h1, h2, ← integral_neg] at H
  simpa only [he] using H

/-- Lemma 5.5. -/
public theorem gaussianPairForm : GaussianPairForm.Stmt := by
  classical
  intro η n hn
  obtain ⟨v₁, K, hv₁, hK, hProfile⟩ := gauss_rescaled_profile η
  obtain ⟨u₁, C, hu₁, hC, hScaled⟩ := gauss_scaled_form hn hK
  let u₀ := min v₁ u₁
  refine ⟨u₀, C, lt_min hv₁ hu₁, ?_⟩
  intro d v hw l hl hlt r hdr hr₁ m
  dsimp only
  let h := d / r
  let u := referenceCoupling η h v
  let P := l / ENNReal.ofReal r
  let c (e : GaussPair n) : Plane := r⁻¹ • (m e.1.2 - m e.1.1)
  let V (x : GaussianConfigSpace n) := ∑ e : GaussPair n, gaussScaledPairPotential η h v P c e x
  let w (Y : Fin n → Plane) := 2 * (r ^ 2 * pairSumPotential η d v l (m + r • Y))
  let Q := u / (2 * Real.pi) *
      (∑ i, ∑ j ∈ Finset.Ioi i, periodicGaussSum l r (m i - m j)) +
      C * u ^ 2 + C * u * d ^ 2 / r ^ 2
  have hr : 0 < r := hw.d_pos.trans_le hdr
  have hh : 0 < h := div_pos hw.d_pos hr
  have hh₁ : h ≤ 1 := (div_le_one₀ hr).2 hdr
  obtain ⟨hv, hu₀, χ, hχ, hχmass, hinner, hgrad⟩ :=
    hProfile u₀ d v r (min_le_left _ _) hw hdr hr₁
  obtain ⟨hP₀, hP⟩ := gauss_scaled_period hl hlt hr hr₁
  obtain ⟨B, _, hV⟩ := gauss_scaled_pair_properties hP η hh hh₁ hw.v_pos.le c
  have hVc : Continuous V := continuous_finsetSum _ fun e _ => (hV e).1
  have hwV (Y : Fin n → Plane) : w Y = 2 * V (toLp 2 Y) :=
    congrArg (2 * ·) (gauss_scale_potential η d v l hr m Y).symm
  have hwb : MemLp w ⊤ (stdGaussianConfig n) := by
    have hTo : Continuous (@toLp 2 (Fin n → Plane)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Plane)).symm.continuous
    have he : w = fun Y => 2 * V (toLp 2 Y) := funext hwV
    rw [he]
    refine memLp_top_of_bound (continuous_const.mul (hVc.comp hTo)).aestronglyMeasurable
      (2 * ((Fintype.card (GaussPair n) : ℝ) * B)) (ae_of_all _ fun Y => ?_)
    rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (g := fun _ => B) (fun e (_ : e ∈ Finset.univ) => ((hV e).2 _).2)
  change ∀ q ∈ closure (smoothGaussianJets n), _ ≤ Q * _
  refine gauss_transfer_jets hwb fun f hf hfc => ?_
  have hCpair (e : GaussPair n) : periodize P (heatKernel 2) (c e) =
      (4 * Real.pi)⁻¹ * periodicGaussSum l r (m e.1.1 - m e.1.2) := by
    rw [show c e = r⁻¹ • (-(m e.1.1 - m e.1.2)) by dsimp only [c]; rw [neg_sub],
      gauss_scale_heat_center l hr]
  have hSum :
      2 * u * (∑ e : GaussPair n, periodize P (heatKernel 2) (c e)) =
        u / (2 * Real.pi) *
          (∑ i, ∑ j ∈ Finset.Ioi i, periodicGaussSum l r (m i - m j)) := by
    simp_rw [hCpair]
    rw [← Finset.mul_sum, gauss_sum_pair (fun p => periodicGaussSum l r (m p.1 - m p.2))]
    field_simp [Real.pi_ne_zero]
    ring
  have hCoeff :
      2 * u * (∑ e : GaussPair n, periodize P (heatKernel 2) (c e)) + C * u ^ 2 + C * u * h ^ 2 = Q := by
    rw [hSum]
    dsimp only [Q, h]
    rw [div_pow, ← mul_div_assoc]
  have hF : ∀ F : GaussianConfigSpace n → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      -(∫ x, (‖gradient F x‖ ^ 2 - 2 * V x * F x ^ 2) ∂stdGaussian (GaussianConfigSpace n)) ≤
        Q * ∫ x, F x ^ 2 ∂stdGaussian (GaussianConfigSpace n) := by
    intro F hF hFc
    have H := hScaled hP₀ hP η hh hh₁ hw.v_pos hv (hu₀.trans (min_le_right _ _))
      hχ hχmass hinner hgrad c F hF hFc
    change _ ≤ (2 * u * (∑ e : GaussPair n, periodize P (heatKernel 2) (c e)) +
      C * u ^ 2 + C * u * h ^ 2) * ∫ x, F x ^ 2 ∂stdGaussian (GaussianConfigSpace n) at H
    rwa [hCoeff] at H
  change (∫ Y, (w Y * f Y ^ 2 - gradSq f Y) ∂stdGaussianConfig n) ≤
    Q * ∫ Y, f Y ^ 2 ∂stdGaussianConfig n
  simp_rw [hwV]
  exact gauss_smooth_transfer hVc hf hfc hF

end KPZ

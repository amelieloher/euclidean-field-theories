module

public import SigmaModel.Proofs.Geom.Energy.Cutoff
public import SigmaModel.Statements.Geom.Assembly

/-! InsertionRoundEnergy, P2:L3982 and L4509. The radial signed area bound. -/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace SigmaModel

noncomputable section

namespace InsertionEnergyAux

private theorem norm_deriv {x : E2} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E2 => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := (hasFDerivAt_id x).norm_sq.sqrt (by simpa using hx)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at h
  have he : (1 / (2 * ‖x‖)) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul]
    field_simp
    simp [two_smul, two_mul]
  rwa [he] at h

private theorem round_algebra (a b r x y : ℝ) (hr : r ≠ 0)
    (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    (a - b * x / r * x) ^ 2 + (b * x / r * y) ^ 2 +
      (b * y / r * x) ^ 2 + (a - b * y / r * y) ^ 2 =
      a ^ 2 + (a - r * b) ^ 2 := by
  field_simp
  linear_combination
    (-(2 * a * b * r) + b ^ 2 * (x ^ 2 + y ^ 2 + r ^ 2)) * hxy

/-- The radial energy density in terms of the amplitude and its derivative. -/
def roundDensity (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (a r ^ 2 + (a r - r * deriv a r) ^ 2) / (r ^ 2 + a r ^ 2) ^ 2

private theorem round_density_eq {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {x : E2} (hx : x ≠ 0) :
    insertionEnergyDensity (insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2)) x =
      roundDensity (fun r => t * ψ (r / R)) ‖x‖ := by
  let a := fun r => t * ψ (r / R)
  let q := insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2)
  have ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a :=
    contDiff_const.mul (hψ.1.comp (contDiff_id.div_const R))
  have hA := (ha.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (norm_deriv hx)
  have hq := (cutoff_smooth hψ hR ht (ContinuousLinearEquiv.refl ℝ E2)).differentiable
    (by simp) x
  have hden : 0 < ‖x‖ ^ 2 + a ‖x‖ ^ 2 := by
    have := norm_pos_iff.mpr hx
    positivity
  have hq' : DifferentiableAt ℝ (fun y : E2 => rational y (a ‖y‖)) x := by
    simpa only [q, profile_eq_rational, ContinuousLinearEquiv.refl_apply] using hq
  have hm (v : E2) :
      ‖fderiv ℝ (fun y : E2 => rational y (a ‖y‖)) x v‖ ^ 2 =
        4 * ‖a ‖x‖ • v - ((deriv a ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)) v • x‖ ^ 2 /
          (‖x‖ ^ 2 + a ‖x‖ ^ 2) ^ 2 := by
    simpa only [Function.comp_apply, id_eq, ContinuousLinearMap.id_apply] using
      rational_metric (hasFDerivAt_id x) hA hden.ne' hq' v
  have heq : q = fun y => rational y (a ‖y‖) := by
    dsimp only [q]
    rw [profile_eq_rational]
    simp only [ContinuousLinearEquiv.refl_apply, a]
  change insertionEnergyDensity q x = roundDensity a ‖x‖
  rw [heq]
  unfold insertionEnergyDensity
  simp_rw [hm]
  have hs (i : Fin 2) :
      ((deriv a ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)) (EuclideanSpace.single i 1) =
        deriv a ‖x‖ * x i / ‖x‖ := by
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, div_eq_mul_inv]
    ring
  simp only [hs]
  rw [Fin.sum_univ_two, roundDensity]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.single_apply]
  have hxnorm : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have halg := round_algebra (a ‖x‖) (deriv a ‖x‖) ‖x‖ (x 0) (x 1)
    (norm_ne_zero_iff.mpr hx) hxnorm
  linear_combination (2 / (x 0 ^ 2 + x 1 ^ 2 + a ‖x‖ ^ 2) ^ 2) * halg

private theorem round_area {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (ha0 : a 0 ≠ 0) {L : ℝ} (hL : 0 < L) (haL : a L = 0)
    (hint : IntegrableOn (fun r => r * roundDensity a r) (Ioi 0)) :
    2 ≤ ∫ r in Ioi 0, r * roundDensity a r := by
  let F := fun r => 2 * r ^ 2 / (r ^ 2 + a r ^ 2)
  let G := fun r => 4 * r * a r * (a r - r * deriv a r) / (r ^ 2 + a r ^ 2) ^ 2
  have hden (r : ℝ) : 0 < r ^ 2 + a r ^ 2 := by
    by_cases hr : r = 0
    · subst r
      positivity
    · positivity
  have hF (r : ℝ) : HasDerivAt F (G r) r := by
    have hr := (hasDerivAt_id r).fun_pow 2
    have har := (ha.differentiable (by decide) r).hasDerivAt
    convert (hr.const_mul 2).fun_div (hr.fun_add (har.fun_pow 2)) (hden r).ne' using 1
    · funext s
      rfl
    · simp only [G, id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_one]
      ring
  have hcont : Continuous G := by
    have hd := ha.continuous_deriv (by decide)
    unfold G
    exact (by fun_prop : Continuous (fun r => 4 * r * a r * (a r - r * deriv a r))).div
      (by fun_prop) (fun r => pow_ne_zero 2 (hden r).ne')
  have hGi : IntervalIntegrable G volume 0 L := hcont.intervalIntegrable _ _
  have hi : IntervalIntegrable (fun r => r * roundDensity a r) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hint.mono_set Ioc_subset_Ioi_self
  have hcompare (r : ℝ) (hr : r ∈ Icc 0 L) : G r ≤ r * roundDensity a r := by
    dsimp [G, roundDensity]
    have hh := mul_nonneg hr.1 (sq_nonneg (a r - (a r - r * deriv a r)))
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have hftc : (∫ r in 0..L, G r) = 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r) hGi]
    simp [F, haL, pow_ne_zero 2 hL.ne']
  calc
    2 = ∫ r in 0..L, G r := hftc.symm
    _ ≤ ∫ r in 0..L, r * roundDensity a r :=
      intervalIntegral.integral_mono_on hL.le hGi hi hcompare
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hL.le]
      refine setIntegral_mono_set hint ?_ Ioc_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      exact mul_nonneg hr.le (by unfold roundDensity; positivity)

private theorem round_lower (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    4 * Real.pi ≤ insertionEnergy
      (insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2)) := by
  let a := fun r => t * ψ (r / R)
  let q := insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2)
  have ha : ContDiff ℝ 1 a := contDiff_const.mul
    ((hψ.1.of_le (by simp)).comp (contDiff_id.div_const R))
  have ha0 : a 0 ≠ 0 := by
    simp [a, hψ.2.2.1 0 (by norm_num), ht.ne']
  have haL : a (2 * R) = 0 := by
    dsimp [a]
    rw [show 2 * R / R = 2 by field_simp, hψ.2.2.2 2 le_rfl, mul_zero]
  have hq := cutoff_integrable hψ hR ht (ContinuousLinearEquiv.refl ℝ E2)
  have hne : ∀ᵐ x : E2, x ≠ 0 := by
    rw [ae_iff]
    simp
  have he : insertionEnergyDensity q =ᵐ[volume] fun x => roundDensity a ‖x‖ := by
    filter_upwards [hne] with x hx
    exact round_density_eq hψ hR ht hx
  have hi := (radial_integrable_iff (roundDensity a)).mp (hq.congr he)
  have hlo := round_area ha ha0 (show 0 < 2 * R by positivity) haL hi
  change _ ≤ ∫ x, insertionEnergyDensity q x
  rw [integral_congr_ae he, radial_integral]
  nlinarith [mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]

end InsertionEnergyAux

theorem InsertionRoundEnergy.proof : InsertionRoundEnergy.Stmt := by
  intro ψ hψ
  obtain ⟨C, hC, hupper⟩ :=
    insertionRoundUpper_of_comparison InsertionAnisotropicEnergy.proof
      InsertionCutoffEnergy.proof ψ hψ
  refine ⟨C, hC, ?_⟩
  intro D t hD ht
  obtain ⟨hi, hu⟩ := hupper D t hD ht
  exact ⟨hi, InsertionEnergyAux.round_lower ψ hψ (by positivity) ht, hu⟩

end
end SigmaModel

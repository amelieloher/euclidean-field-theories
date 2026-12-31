module

public import Phi44Eps.Proofs.S1112.Bounds.PairWeights
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Compare.Profile
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# Weighted convolutions for the covariance forcing

Paper lines 4494–4499. The shift factor is a signed sum of an atom and
the shifted covariance. The close-points estimate bounds the inverse-square
moment of its convolution with a measure whose combined weight is finite.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

@[expose] public noncomputable def covWeight (μ : SignedMeasure Space) : ℝ≥0∞ :=
    ∫⁻ x, (spatialMoment x + inverseSquare x) ∂μ.variation

public theorem covWeight_eq (μ : SignedMeasure Space) : covWeight μ = (∫⁻ x, spatialMoment x ∂μ.variation) + ∫⁻ x, inverseSquare x ∂μ.variation := by
  rw [covWeight, lintegral_add_left spatialMoment_measurable]

public theorem covWeight_mass (μ : SignedMeasure Space) : μ.variation univ ≤ covWeight μ := by
  exact (mass_le_spatialMoment _).trans (lintegral_mono fun _ => le_self_add)

public theorem covWeight_add (μ ν : SignedMeasure Space) : covWeight (μ + ν) ≤ covWeight μ + covWeight ν := by
  unfold covWeight
  exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)

public theorem covWeight_sub (μ ν : SignedMeasure Space) : covWeight (μ - ν) ≤ covWeight μ + covWeight ν := by
  unfold covWeight
  exact (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_eq (lintegral_add_measure _ _ _)

public theorem covWeight_smul (c : ℝ) (μ : SignedMeasure Space) : covWeight (c • μ) = ENNReal.ofReal |c| * covWeight μ := by
  rw [covWeight, VectorMeasure.variation_smul, ← Measure.coe_nnreal_smul, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs, lintegral_smul_measure, smul_eq_mul]
  rfl

public theorem cov_spatial_conv (μ ν : SignedMeasure Space) :
    ∫⁻ z, spatialMoment z ∂(signedConv μ ν).variation ≤ 2 * (∫⁻ x, spatialMoment x ∂μ.variation) * (∫⁻ y, spatialMoment y ∂ν.variation) := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have := KernelNorm.isFiniteMeasure_variation ν
  refine (KernelNorm.lintegral_variation_conv_le μ ν spatialMoment_measurable).trans ?_
  have he (x y : Space) : spatialMoment (x + y) ≤ 2 * spatialMoment x * spatialMoment y := by
    simp only [spatialMoment]
    calc
      _ ≤ ENNReal.ofReal (2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have h := pow_le_pow_left₀ (norm_nonneg (x + y)) (norm_add_le x y) 2
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 + ‖x‖ ^ 2)), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  refine (lintegral_mono fun x => lintegral_mono (he x)).trans_eq ?_
  simp_rw [lintegral_const_mul _ spatialMoment_measurable]
  have hm : Measurable (fun x => 2 * spatialMoment x) := measurable_const.mul spatialMoment_measurable
  rw [lintegral_mul_const _ hm, lintegral_const_mul _ spatialMoment_measurable]

public theorem cov_inverse_conv (μ ν : SignedMeasure Space) {β : ℝ} {A : ℝ≥0∞}
    (hμ : ∀ᵐ x ∂μ.variation, x ≠ 0)
    (hν : ∀ y : Space, y ≠ 0 → ∫⁻ x, inverseSquare (x - y) ∂ν.variation ≤ A * (1 + inversePower β y)) :
    ∫⁻ z, inverseSquare z ∂(signedConv μ ν).variation ≤ A * (μ.variation univ + ∫⁻ x, inversePower β x ∂μ.variation) := by
  refine (KernelNorm.lintegral_variation_conv_le μ ν inverseSquare_measurable).trans ?_
  have h (x : Space) (hx : x ≠ 0) : ∫⁻ y, inverseSquare (x + y) ∂ν.variation ≤ A * (1 + inversePower β x) := by
    have hh := hν (-x) (neg_ne_zero.mpr hx)
    simpa only [sub_neg_eq_add, add_comm, inversePower, enorm_neg] using hh
  refine (lintegral_mono_ae (hμ.mono h)).trans_eq ?_
  have hm : Measurable (fun x : Space => 1 + inversePower β x) := measurable_const.add (inversePower_measurable β)
  rw [lintegral_const_mul _ hm, lintegral_add_left measurable_const, lintegral_one]

public theorem cov_weight_conv (μ ν : SignedMeasure Space) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 2)
    {A M V : ℝ≥0∞} (hV : V ≠ ∞) (hμ : covWeight μ ≤ V)
    (hν : ∫⁻ x, spatialMoment x ∂ν.variation ≤ M)
    (hclose : ∀ y : Space, y ≠ 0 → ∫⁻ x, inverseSquare (x - y) ∂ν.variation ≤ A * (1 + inversePower β y)) :
    covWeight (signedConv μ ν) ≤ (2 * M + 2 * A) * V := by
  have hμs : ∫⁻ x, spatialMoment x ∂μ.variation ≤ V := (lintegral_mono fun _ => le_self_add).trans hμ
  have hμi : ∫⁻ x, inverseSquare x ∂μ.variation ≤ V := (lintegral_mono fun _ => le_add_self).trans hμ
  have hμa : ∀ᵐ x ∂μ.variation, x ≠ 0 := by
    refine ae_ne_zero_of_inversePower (by norm_num : 0 < (2 : ℝ)) _ ?_
    simp_rw [inversePower_two]
    exact ne_top_of_le_ne_top hV hμi
  have hs := cov_spatial_conv μ ν
  have hi := cov_inverse_conv μ ν hμa hclose
  have hβμ := (inversePower_bound_of_square hβ hβ' μ.variation).trans hμ
  rw [covWeight_eq]
  refine add_le_add (hs.trans (mul_le_mul' (mul_le_mul' le_rfl hμs) hν)) (hi.trans (mul_le_mul' le_rfl (add_le_add ((covWeight_mass μ).trans hμ) hβμ))) |>.trans_eq ?_
  ring

public theorem cov_weight_conv_self (ν : SignedMeasure Space) {β : ℝ} (hβ : 0 < β)
    {A M : ℝ≥0∞} (hA : A ≠ ∞) (hν : ∫⁻ x, spatialMoment x ∂ν.variation ≤ M)
    (hclose : ∀ y : Space, y ≠ 0 → ∫⁻ x, inverseSquare (x - y) ∂ν.variation ≤ A * (1 + inversePower β y))
    (hweak : ∀ y : Space, y ≠ 0 → ∫⁻ x, inversePower β (x - y) ∂ν.variation ≤ A) :
    covWeight (signedConv ν ν) ≤ 2 * M ^ 2 + A * (M + A) := by
  have hw := inversePower_at_origin ν.variation hweak
  have hne := ae_ne_zero_of_inversePower hβ ν.variation (ne_top_of_le_ne_top hA hw)
  rw [covWeight_eq]
  refine add_le_add ((cov_spatial_conv ν ν).trans ((mul_le_mul' (mul_le_mul' le_rfl hν) hν).trans_eq (by ring))) ?_
  exact (cov_inverse_conv ν ν hne hclose).trans (mul_le_mul' le_rfl (add_le_add ((mass_le_spatialMoment _).trans hν) hw))

public theorem signedConv_dirac_zero (μ : SignedMeasure Space) : signedConv μ (VectorMeasure.dirac 0 1) = μ := by
  refine LatticeOps.ext_integral fun f hf hB => ?_
  rw [LatticeOps.integral_conv _ _ hf hB]
  simp

public theorem shift_conv_weight (μ ν : SignedMeasure Space) (u : ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 2)
    {A M V U : ℝ≥0∞} (hV : V ≠ ∞) (hμ : covWeight μ ≤ V) (hu : ENNReal.ofReal |u| ≤ U)
    (hν : ∫⁻ x, spatialMoment x ∂ν.variation ≤ M)
    (hclose : ∀ y : Space, y ≠ 0 → ∫⁻ x, inverseSquare (x - y) ∂ν.variation ≤ A * (1 + inversePower β y)) :
    covWeight (signedConv μ (VectorMeasure.dirac 0 1 + u • ν)) ≤ (1 + U * (2 * M + 2 * A)) * V := by
  rw [Compare.conv_add_right, Compare.conv_smul_right, signedConv_dirac_zero]
  refine (covWeight_add _ _).trans ?_
  rw [covWeight_smul]
  exact (add_le_add hμ (mul_le_mul' hu (cov_weight_conv μ ν hβ hβ' hV hμ hν hclose))).trans_eq (by ring)

end Phi44Eps.Proofs.Bounds

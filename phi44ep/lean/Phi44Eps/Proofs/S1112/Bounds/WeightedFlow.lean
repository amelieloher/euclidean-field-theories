module

public import Phi44Eps.Proofs.S1112.Bounds.Pinned
import Phi44Eps.Proofs.S1112.Bounds.Mixing
import Phi44Eps.Proofs.S1112.Bounds.KernelMeasurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating the scaled vertex equation with a homogeneous weight

Paper lines 4482–4492. The positive and negative parts of the unit-scale
right hand side can be integrated after dilation. For a homogeneous
weight of degree `d`, the integral gives the factor `(p + d)⁻¹`.
-/

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

private theorem pinEven_weight {m : ℕ} [NeZero m] (μ : SignedMeasure (Fin m → Space))
    (w : (Fin m → Space) → ℝ≥0∞) (hw : Measurable w)
    (hp : ∀ z, w (pinConfig z) = w z) (hn : ∀ z, w (-z) = w z) :
    ∫⁻ z, w z ∂(pinEven μ).variation ≤ ∫⁻ z, w z ∂μ.variation := by
  have hpin : Measurable (pinConfig : (Fin m → Space) → (Fin m → Space)) := by unfold pinConfig; fun_prop
  refine (lintegral_mono' (pinEven_majorant μ) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_add_measure, lintegral_map hw measurable_neg]
  simp_rw [hn]
  rw [lintegral_map hw hpin]
  simp_rw [hp]
  rw [← two_mul, ← mul_assoc, show ENNReal.ofReal (1 / 2) * 2 = 1 by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]; norm_num, one_mul]

private theorem lintegral_unit_power {e : ℝ} (he : -1 < e) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ e) = ENNReal.ofReal (1 / (e + 1)) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := e) he
  have hio : IntegrableOn (fun t : ℝ => t ^ e) (Ioo 0 1) := hi.1.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hio ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht => Real.rpow_nonneg ht.1.le _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl he), Real.one_rpow, Real.zero_rpow (by linarith : e + 1 ≠ 0), sub_zero]

/-- The integrated equation at unit cutoff, estimated with a homogeneous
translation-invariant weight. `P` and `Q` represent the positive and negative
contributions to the unit-scale right hand side. -/
public theorem scaled_flow_weight {m : ℕ} [NeZero m] {p d : ℝ} (hp : 1 ≤ p) (hpd : 0 < p + d)
    (R : SignedMeasure (Fin m → Space)) (P Q : Measure (Fin m → Space)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hReven : R.map (fun z => -z) = R) (hRpin : ∀ᵐ z ∂R.variation, z 0 = 0)
    (hF : ∀ q : Fin m → Space, ∑ i, q i = 0 → signedConfigFourier R q =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (configFourier P (fun i => t • q i) - configFourier Q (fun i => t • q i)))
    (w : (Fin m → Space) → ℝ≥0∞) (hw : Measurable w)
    (hpin : ∀ z, w (pinConfig z) = w z) (hneg : ∀ z, w (-z) = w z)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, w (fun i => t • z i) = ENNReal.ofReal (t ^ d) * w z) :
    ∫⁻ z, w z ∂R.variation ≤ ENNReal.ofReal (1 / (p + d)) * ((∫⁻ z, w z ∂P) + ∫⁻ z, w z ∂Q) := by
  let I := Ioo (0 : ℝ) 1
  let κ : Measure I := (volume : Measure ℝ).comap Subtype.val
  have hκ : IsFiniteMeasure κ := by
    refine ⟨?_⟩
    have he := map_comap_subtype_coe (μ := (volume : Measure ℝ)) (s := I) measurableSet_Ioo
    change κ.map Subtype.val = volume.restrict I at he
    rw [show κ univ = (κ.map Subtype.val) univ by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ], he, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let dil (t : I) (z : Fin m → Space) : Fin m → Space := fun i => (t : ℝ) • z i
  let K (M : Measure (Fin m → Space)) : I → Measure (Fin m → Space) := fun t => ENNReal.ofReal ((t : ℝ) ^ (p - 1)) • M.map (dil t)
  have hK (M : Measure (Fin m → Space)) [IsFiniteMeasure M] : Measurable (K M) := by
    exact measurable_smul_family (by fun_prop) (measurable_map_family M (g := fun w : I × (Fin m → Space) => dil w.1 w.2) (by dsimp [dil]; fun_prop))
  let kp : Kernel I (Fin m → Space) := ⟨K P, hK P⟩
  let kn : Kernel I (Fin m → Space) := ⟨K Q, hK Q⟩
  have hbound (M : Measure (Fin m → Space)) [IsFiniteMeasure M] (t : I) : K M t univ ≤ M univ := by
    dsimp [K]
    rw [Measure.map_apply (by dsimp [dil]; fun_prop) MeasurableSet.univ, preimage_univ]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (Real.rpow_le_one t.property.1.le t.property.2.le (sub_nonneg.mpr hp)))
  have hkp : IsFiniteKernel kp := ⟨⟨_, measure_lt_top P _, hbound P⟩⟩
  have hkn : IsFiniteKernel kn := ⟨⟨_, measure_lt_top Q _, hbound Q⟩⟩
  let D := signedDiff (kp ∘ₘ κ) (kn ∘ₘ κ)
  have hqf (M : Measure (Fin m → Space)) (q : Fin m → Space) (t : I) : configFourier (K M t) q = (t : ℝ) ^ (p - 1) * configFourier M (fun i => (t : ℝ) • q i) := by
    dsimp only [K]
    have hd : Measurable (dil t) := by dsimp [dil]; fun_prop
    have hc : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
    rw [config_fourier_smul _ (Real.rpow_nonneg t.property.1.le _), configFourier, integral_map hd.aemeasurable hc.aestronglyMeasurable]
    simp only [configFourier, dil, real_inner_smul_right, real_inner_smul_left]
  have hD (q : Fin m → Space) : signedConfigFourier D q = ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (configFourier P (fun i => t • q i) - configFourier Q (fun i => t • q i)) := by
    have hc : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
    have hh := (signed_mix_integral κ kp kn hc.measurable 1 (fun _ => Real.abs_cos_le_one _)).2
    change signedConfigFourier D q = ∫ t, signedConfigFourier (signedDiff (kp t) (kn t)) q ∂κ at hh
    rw [hh]
    simp_rw [signed_config_diff_fourier]
    have he (t : I) : configFourier (kp t) q - configFourier (kn t) q = (t : ℝ) ^ (p - 1) * (configFourier P (fun i => (t : ℝ) • q i) - configFourier Q (fun i => (t : ℝ) • q i)) := by
      change configFourier (K P t) q - configFourier (K Q t) q = _
      rw [hqf, hqf, mul_sub]
    simp_rw [he]
    exact integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo (fun t : ℝ => t ^ (p - 1) * (configFourier P (fun i => t • q i) - configFourier Q (fun i => t • q i)))
  have hEq : R = pinEven D := by
    refine config_fourier_unique _ _ hReven (pinEven_even D) hRpin (pinEven_pinned D) fun q hq => ?_
    rw [pinEven_fourier D q hq, hD]
    exact hF q hq
  have hW (M : Measure (Fin m → Space)) (t : I) : ∫⁻ z, w z ∂K M t = ENNReal.ofReal ((t : ℝ) ^ (p + d - 1)) * ∫⁻ z, w z ∂M := by
    dsimp only [K]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hw (by dsimp [dil]; fun_prop)]
    simp_rw [dil, hhom _ t.property.1]
    rw [lintegral_const_mul _ hw, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg t.property.1.le _), ← Real.rpow_add t.property.1]
    congr 3
    ring
  have hWcomp (k : Kernel I (Fin m → Space)) [IsFiniteKernel k] (M : Measure (Fin m → Space)) (hk : ∀ t, k t = K M t) :
      ∫⁻ z, w z ∂(k ∘ₘ κ) = ENNReal.ofReal (1 / (p + d)) * ∫⁻ z, w z ∂M := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ hw]
    simp_rw [Kernel.const_apply, hk, hW]
    rw [lintegral_mul_const _ (by fun_prop)]
    change (∫⁻ t : Ioo (0 : ℝ) 1, ENNReal.ofReal ((t : ℝ) ^ (p + d - 1)) ∂(volume : Measure ℝ).comap Subtype.val) * _ = _
    rw [lintegral_subtype_comap measurableSet_Ioo (fun t : ℝ => ENNReal.ofReal (t ^ (p + d - 1))), lintegral_unit_power (by linarith : -1 < p + d - 1), sub_add_cancel]
  rw [hEq]
  refine (pinEven_weight D w hw hpin hneg).trans ((lintegral_mono' (signed_mix_majorant κ kp kn) le_rfl).trans_eq ?_)
  rw [lintegral_add_measure, hWcomp kp P (fun _ => rfl), hWcomp kn Q (fun _ => rfl), mul_add]

end Phi44Eps.Proofs.Bounds

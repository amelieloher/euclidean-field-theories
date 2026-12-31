module

public import Phi44.Proofs.S1314.Generator.LaplacePairing
public import Phi44.Proofs.S1314.Generator.Dynkin
import all Phi44.Proofs.S1314.Generator.Pairing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Laplace transform of the tested cylinder equation. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff ENNReal InnerProductSpace BoundedContinuousFunction Topology

namespace Phi44.Proofs.Generator

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : ℝ} {φ : ℝ → Ω → Field}

omit [IsProbabilityMeasure P] in
private theorem pairing_zero_inner {μ : Measure Field} (h : HasLaw (φ 0) μ P) (G U : L2 μ) :
    timePairing φ P G U 0 = ⟪G, U⟫_ℝ := by
  rw [timePairing, L2.inner_def]
  have hi := (Lp.memLp G).integrable_mul (Lp.memLp U)
  calc
    _ = ∫ x, G x * U x ∂μ := h.integral_comp hi.aestronglyMeasurable
    _ = _ := by simp only [RCLike.inner_apply', RCLike.conj_to_real]

/-- At every positive decay rate the Laplace pairing has the correct value on
the image of a cylinder under the shifted generator. -/
public theorem cylinder_laplace_identity (hwalk : WalkBounds.Stmt) (hg : 0 ≤ g)
    (hμ : CriticalLawWellDefined g) {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    (hφ : IsCriticalLangevin g ξ φ P) (hstat : IsStationaryProcess φ P)
    {S : Finset Site} {f : Field → ℝ} (hf : IsBoundedSmoothCylinder f S)
    (U V : L2 (criticalLaw g))
    (hU : (fun x => U x) =ᵐ[criticalLaw g] f)
    (hV : (fun x => V x) =ᵐ[criticalLaw g] cylinderGenerator g S f)
    (s : ℝ) (hs : 0 < s) (G : L2 (criticalLaw g)) :
    laplacePairing φ P s G (s • U - V : L2 (criticalLaw g)) = ⟪G, U⟫_ℝ := by
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_criticalLaw
  have hLaw (t : ℝ) (ht : 0 ≤ t) : HasLaw (φ t) μ P := stationary_marginal hstat hφ.initial_law ht
  have hc : ∀ᵐ w ∂P, ContinuousOn (fun t => φ t w) (Ici 0) :=
    hφ.continuous.mono fun w h => continuousOn_pi.2 h
  let J (G : L2 μ) := laplacePairing φ P s G (s • U - V : L2 μ)
  let K (G : L2 μ) := ⟪G, U⟫_ℝ
  have hJ : Continuous J := laplace_pairing_continuous_initial hLaw hc s hs _
  have hK : Continuous K := continuous_id.inner continuous_const
  have hDense := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
  apply congrFun (hDense.equalizer hJ hK ?_) G
  funext b
  let G' : L2 μ := BoundedContinuousFunction.toLp 2 μ ℝ b
  let D := timePairing φ P G' U
  let D' := timePairing φ P G' V
  have hG' := BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) b
  have ht (t : ℝ) (ht : 0 ≤ t) : D t - D 0 = ∫ r in (0 : ℝ)..t, D' r := by
    have H := critical_cylinder_dynkin hwalk hg hμ hφ hstat hf b b.continuous.measurable
      (fun x => b.norm_coe_le_norm x) ht
    have he (r : ℝ) (hr : 0 ≤ r) : D r = timePairing φ P b f r :=
      time_pairing_congr_law hLaw hr hG' hU
    rw [he t ht, he 0 le_rfl]
    refine H.trans (intervalIntegral.integral_congr fun r hr => ?_)
    rw [uIcc_of_le ht] at hr
    exact (time_pairing_congr_law hLaw hr.1 hG' hV).symm
  have hDc := time_pairing_continuous_l2 hLaw hc U G'
  have hD'c := time_pairing_continuous_l2 hLaw hc V G'
  have hD (t : ℝ) (ht' : 0 < t) : HasDerivAt D (D' t) t := by
    let H := D' ∘ fun r : ℝ => max r 0
    have Hc : Continuous H :=
      hD'c.comp_continuous (continuous_id.max continuous_const) fun r => le_max_right _ _
    have He (r : ℝ) (hr : 0 ≤ r) : H r = D' r := by simp only [H, Function.comp_apply, max_eq_left hr]
    have h := (intervalIntegral.integral_hasDerivAt_right (Hc.intervalIntegrable (μ := volume) 0 t)
      Hc.stronglyMeasurable.stronglyMeasurableAtFilter Hc.continuousAt).add_const (D 0)
    rw [He t ht'.le] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht'] with r hr
    have he : (∫ a in (0 : ℝ)..r, H a) = ∫ a in (0 : ℝ)..r, D' a :=
      intervalIntegral.integral_congr fun a ha => He a (by
        rw [uIcc_of_le hr.le] at ha
        exact ha.1)
    rw [he]
    exact eq_add_of_sub_eq (ht r hr.le)
  let Y (t : ℝ) := Real.exp (-s * t) * D t
  have hYc : ContinuousWithinAt Y (Ici 0) 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt.mul
      (hDc 0 le_rfl)
  let W : L2 μ := s • U - V
  have hY' (t : ℝ) (ht' : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt Y (-(Real.exp (-s * t) * timePairing φ P G' W t)) t := by
    have h := (((hasDerivAt_id t).const_mul (-s)).exp).mul (hD t ht')
    have hW : timePairing φ P G' W t = s * D t - D' t := by
      unfold W
      rw [time_pairing_sub_l2 hLaw _ _ _ ht'.le, time_pairing_smul_l2 hLaw _ _ _ ht'.le]
    rw [hW]
    change HasDerivAt Y (Real.exp (-s * t) * (-s * 1) * D t + Real.exp (-s * t) * D' t) t at h
    exact h.congr_deriv (by ring)
  have hYt : Tendsto Y atTop (𝓝 0) := by
    have hsT : Tendsto (fun t : ℝ => s * t) atTop atTop := by
      refine tendsto_atTop.2 fun y => (eventually_ge_atTop (y / s)).mono fun x hx => ?_
      exact (div_le_iff₀ hs).mp hx |>.trans_eq (mul_comm _ _)
    have hbound : ∀ᶠ t : ℝ in atTop, ‖Y t‖ ≤ Real.exp (-(s * t)) * (‖G'‖ * ‖U‖) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      unfold Y
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul]
      exact mul_le_mul_of_nonneg_left (pairing_bound hLaw U G' ht) (Real.exp_nonneg _)
    exact squeeze_zero_norm' hbound (by simpa only [zero_mul, Function.comp_apply] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsT).mul_const (‖G'‖ * ‖U‖))
  have hI := (laplace_pairing_integrable hLaw hc W G' s hs).2
  have H := integral_Ioi_of_hasDerivAt_of_tendsto hYc hY' hI.neg hYt
  rw [integral_neg, zero_sub, neg_inj] at H
  change (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * timePairing φ P G' W t) = _ at H
  change J G' = K G'
  change laplacePairing φ P s G' W = _
  rw [laplacePairing, H]
  simp only [Y, mul_zero, Real.exp_zero, one_mul, D, K]
  exact pairing_zero_inner (hLaw 0 le_rfl) G' U

end Phi44.Proofs.Generator

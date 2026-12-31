module

public import Phi44.Proofs.P1.MobLim.Slow
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Difference quotients of the slow compression

The shifted form equations give the resolvent identity used to differentiate
the compression in Theorem E, Step 3 (paper lines 5055–5056).
-/

open MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs.BL

variable {μ : Measure Field} [IsProbabilityMeasure μ]
variable {C : ℝ} (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)

public noncomputable def response {s : ℝ} (hs : 0 < s) : Ell2 →L[ℝ] L2 μ :=
  (ContinuousLinearMap.fst ℝ (L2 μ) (VecL2 μ)).comp (MobLim.slowResponseGraph hs hC)

public theorem response_apply {s : ℝ} (hs : 0 < s) (f : Ell2) :
    response hC hs f = (MobLim.slowResponseGraph hs hC f).1 := by
  unfold response
  rfl

public theorem compression_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    MobLim.slowCompression ht hC - MobLim.slowCompression hs hC =
      (s - t) • (response hC hs).adjoint.comp (response hC ht) := by
  ext f : 1
  apply ext_inner_right ℝ
  intro g
  let v := MobLim.slowResponseGraph ht hC f
  let w := MobLim.slowResponseGraph hs hC g
  obtain ⟨hv, hvp, hvf⟩ := MobLim.slowResponseGraph_spec ht hC f
  obtain ⟨hw, hwp, hwf⟩ := MobLim.slowResponseGraph_spec hs hC g
  have he := hvf w.1 w.2 hw hwp
  have he' := hwf v.1 v.2 hv hvp
  change ⟪centredField μ v.2, centredField μ w.2⟫_ℝ + t * ⟪v.1, w.1⟫_ℝ = _ at he
  change ⟪centredField μ w.2, centredField μ v.2⟫_ℝ + s * ⟪w.1, v.1⟫_ℝ = _ at he'
  rw [real_inner_comm (centredField μ v.2) (centredField μ w.2), real_inner_comm v.1 w.1] at he' 
  rw [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, inner_sub_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, ← MobLim.slowCompression_symmetric hs hC f g,
    MobLim.slowCompression_apply, MobLim.slowCompression_apply, response_apply, response_apply,
    real_inner_comm g (meanGrad μ v.2)]
  change ⟪g, meanGrad μ v.2⟫_ℝ - ⟪f, meanGrad μ w.2⟫_ℝ = (s - t) * ⟪v.1, w.1⟫_ℝ
  linear_combination he - he'

private theorem centred_sub (V W : VecL2 μ) :
    centredField μ (V - W) = centredField μ V - centredField μ W := by
  have hm : meanGrad μ (V - W) = meanGrad μ V - meanGrad μ W := by
    simp only [meanGrad]
    rw [integral_congr_ae (Lp.coeFn_sub V W)]
    exact integral_sub ((Lp.memLp V).integrable (by norm_num))
      ((Lp.memLp W).integrable (by norm_num))
  have hl (f g : Ell2) : Lp.const 2 μ (f - g) = Lp.const 2 μ f - Lp.const 2 μ g :=
    (Lp.constₗ 2 μ ℝ).map_sub _ _
  rw [centredField, centredField, centredField, hm, hl]
  abel

public theorem response_sub_norm {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : t ≤ s) :
    ‖response hC ht - response hC hs‖ ≤ ((s - t) / t) * ‖response hC hs‖ := by
  have hk : 0 ≤ (s - t) / t := div_nonneg (sub_nonneg.mpr hst) ht.le
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hk (norm_nonneg _))
  intro f
  let u := MobLim.slowResponseGraph hs hC f
  let v := MobLim.slowResponseGraph ht hC f
  let z := v.1 - u.1
  obtain ⟨hu, hup, huf⟩ := MobLim.slowResponseGraph_spec hs hC f
  obtain ⟨hv, hvp, hvf⟩ := MobLim.slowResponseGraph_spec ht hC f
  have hgrad := (gradGraph μ).sub_mem hv hu
  have hperp := (spinSpan μ).toSubmoduleᗮ.sub_mem hvp hup
  have he := hvf z (v.2 - u.2) hgrad hperp
  have he' := huf z (v.2 - u.2) hgrad hperp
  rw [centred_sub] at he he'
  have henergy : ‖centredField μ (v.2 - u.2)‖ ^ 2 + t * ‖z‖ ^ 2 =
      (s - t) * ⟪u.1, z⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, centred_sub, inner_sub_left]
    change _ + t * ⟪v.1 - u.1, z⟫_ℝ = _
    rw [inner_sub_left]
    linear_combination he - he'
  change ‖z‖ ≤ ((s - t) / t) * ‖response hC hs‖ * ‖f‖
  by_cases hz : 0 < ‖z‖
  · have hh : t * ‖z‖ ^ 2 ≤ (s - t) * (‖u.1‖ * ‖z‖) :=
      (le_add_of_nonneg_left (sq_nonneg _)).trans (henergy.le.trans
        (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sub_nonneg.mpr hst)))
    have hh' : t * ‖z‖ ≤ (s - t) * ‖u.1‖ := by
      apply (mul_le_mul_iff_of_pos_right hz).mp
      simpa only [mul_assoc, ← sq] using hh
    calc
      ‖z‖ ≤ ((s - t) / t) * ‖u.1‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm ‖z‖ t]
        exact hh'
      _ ≤ ((s - t) / t) * (‖response hC hs‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left ((response hC hs).le_opNorm f) hk
      _ = _ := (mul_assoc _ _ _).symm
  · rw [le_antisymm (le_of_not_gt hz) (norm_nonneg _)]
    positivity

public theorem mean_le_response {s : ℝ} (hs : 0 < s) (hc : GradientClosable μ)
    {F H : L2 μ} {V : VecL2 μ} (hF : SlowOperatorApply μ F H) (hV : (F, V) ∈ gradGraph μ) :
    ‖meanGrad μ V‖ ≤ ‖response hC hs‖ * ‖H + s • F‖ := by
  obtain ⟨hp, _, W, hW, hform⟩ := hF
  have hWV : W = V := by
    apply sub_eq_zero.mp
    apply hc
    have hh := (gradGraph μ).sub_mem hW hV
    change (F - F, W - V) ∈ gradGraph μ at hh
    rwa [sub_self] at hh
  subst W
  have he : meanGrad μ V = (response hC hs).adjoint (H + s • F) := by
    apply ext_inner_right ℝ
    intro f
    let r := MobLim.slowResponseGraph hs hC f
    obtain ⟨hr, hrp, hrf⟩ := MobLim.slowResponseGraph_spec hs hC f
    have h₁ := hrf F V hV hp
    have h₂ := hform r.1 r.2 hr hrp
    rw [ContinuousLinearMap.adjoint_inner_left, response_apply]
    change ⟪meanGrad μ V, f⟫_ℝ = ⟪H + s • F, r.1⟫_ℝ
    rw [real_inner_comm f (meanGrad μ V), inner_add_left, real_inner_smul_left, ← h₂,
      real_inner_comm (centredField μ r.2) (centredField μ V), real_inner_comm r.1 F]
    exact h₁.symm
  rw [he]
  simpa only [ContinuousLinearMap.adjoint.norm_map] using
    ((response hC hs).adjoint).le_opNorm (H + s • F)

end Phi44.Proofs.BL

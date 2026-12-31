module

public import KPZ.Statements.Sec11.AssemblySupport
import KPZ.Proofs.Sec11.MaxUpdate.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Growth conversions for Theorem C -/

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations

private theorem norm_tendsto_cocompact :
    Tendsto (fun x : Plane => ‖x‖) (cocompact Plane) atTop := by
  simpa only [dist_zero_right] using
    (tendsto_dist_right_cocompact_atTop (0 : Plane))

public theorem heightGrowthConversions : HeightGrowthConversions.Stmt := by
  constructor
  · intro f hf
    apply tendsto_order.2
    refine ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
    obtain ⟨ε, hε, haε⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ a := by
      by_cases hat : a = ⊤
      · exact ⟨1, zero_lt_one, hat ▸ le_top⟩
      · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' hat, (ENNReal.ofReal_toReal hat).le⟩
    obtain ⟨C, hC, hbound⟩ := sublinear_affine_bound f hf (ε / 2) (by positivity)
    have hd : Tendsto (fun T : ℝ => C / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_order.1 hd).2 (ε / 2) (by positivity)] with T hT hcT
    have hsup : initialGrowth f T ≤ ENNReal.ofReal (C / T + ε / 2) := by
      refine iSup_le fun x => ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
      calc
        |f x - f 0| ≤ C + ε / 2 * ‖x‖ := hbound x
        _ ≤ (C / T + ε / 2) * (T + ‖x‖) := by
          have hCT := div_mul_cancel₀ C hT.ne'
          nlinarith [mul_nonneg (div_nonneg hC hT.le) (norm_nonneg x),
            mul_nonneg (show 0 ≤ ε / 2 by positivity) hT.le]
    exact (hsup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))).trans_le haε
  · intro f hf
    let C := (weightedHeight f).toReal
    have hbound (x : Plane) : |f x| / (1 + ‖x‖) ^ (9 / 10 : ℝ) ≤ C := by
      have hx : ENNReal.ofReal (|f x| / (1 + ‖x‖) ^ (9 / 10 : ℝ)) ≤ weightedHeight f :=
        le_iSup (fun y : Plane => ENNReal.ofReal (|f y| / (1 + ‖y‖) ^ (9 / 10 : ℝ))) x
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤
        |f x| / (1 + ‖x‖) ^ (9 / 10 : ℝ))] using ENNReal.toReal_mono hf.ne hx
    have hlim : Tendsto (fun x : Plane => (C * (2 : ℝ) ^ (9 / 10 : ℝ)) *
        ‖x‖ ^ (-(1 / 10) : ℝ)) (cocompact Plane) (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp
        norm_tendsto_cocompact).const_mul (C * (2 : ℝ) ^ (9 / 10 : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact .of_forall fun _ => by positivity
    · filter_upwards [(tendsto_atTop.1 norm_tendsto_cocompact) 1] with x hx
      have hr : 0 < ‖x‖ := zero_lt_one.trans_le hx
      have hpar : (1 + ‖x‖) ^ (9 / 10 : ℝ) ≤ (2 * ‖x‖) ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      calc
        |f x| / ‖x‖ ≤ (C * (1 + ‖x‖) ^ (9 / 10 : ℝ)) / ‖x‖ := by
          apply div_le_div_of_nonneg_right _ hr.le
          exact (div_le_iff₀ (by positivity)).1 (hbound x)
        _ ≤ (C * (2 * ‖x‖) ^ (9 / 10 : ℝ)) / ‖x‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpar ENNReal.toReal_nonneg) hr.le
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, ← mul_assoc, mul_div_assoc,
            ← Real.rpow_sub_one hr.ne']
          congr 2
          norm_num

end KPZ.Foundations

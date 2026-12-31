module

public import SigmaModel.Defs.JoinCont.Cut
import SigmaModel.Proofs.JoinCont.InverseBounds.Proof
import SigmaModel.Proofs.JoinCont.CutChart.Chart
import SigmaModel.Proofs.JoinCont.CutChart.Profile
import SigmaModel.Proofs.JoinCont.CutTail.Field
import SigmaModel.Proofs.JoinCont.ReplaceLinear.Chart

/-!
The cut field of `JoinContReplaceLinear`, P2:L4129, L4137–4141 (C4): on the disk of radius
`3 Q η` about a root it is the rational profile of the reflected, rescaled finite chart, and away
from these disks it is north inside the circle of radius `r`.
-/

public section

namespace SigmaModel
namespace JoinContReplaceLinear

variable {ψ : ℝ → ℝ} {R r Q η : ℝ} {v : JoinContField} {y : E2} {roots : Finset E2}

/-- At time one the multiplier is the radial one. -/
private theorem cut_one (x : E2) : joinCutInterior ψ v r y η Q roots 1 x = if ‖x‖ < r then
    halfSpaceMobius 0 (joinCutMultiplier ψ Q η roots x) (halfSpaceMobius y η (v x))
    else v x := by
  simp only [joinCutInterior, sub_self, zero_add, one_mul]

/-- The cut field on the disk about a root. -/
theorem cut_in (hψ : InsertionCutoff ψ) (hrR : r < R) (hv : JoinContRegular R v)
    (hQ : 0 < Q) (hη : 0 < η) (h : JoinContRootDisks v r y η Q roots)
    {z x : E2} (hz : z ∈ roots) (hx : ‖x - z‖ < 3 * Q * η) :
    joinCutInterior ψ v r y η Q roots 1 x =
      joinChartProfile (ψ (‖η⁻¹ • (x - z)‖ / Q))
        (joinConj (η⁻¹ • ((joinStereo ∘ v) (z + η • η⁻¹ • (x - z)) - y))) := by
  obtain ⟨hmem, hsub, hdisj⟩ := h
  have hQη : 0 < Q * η := mul_pos hQ hη
  have hxD : x ∈ joinChartDomain v r := hsub z hz (mem_closedBall_iff_norm.2 hx.le)
  have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hxD.1
  have hxR : x ∈ joinContRegion R := Metric.ball_subset_ball (by linarith) hxD.1
  have h2 : v x 2 ≠ 1 := fun h =>
    hxD.2 (JoinContInverseBounds.eq_joinNorth_of_apply_two (hv.2 x hxR) h)
  have hfar (w : E2) (hw : w ∈ roots) (hne : w ≠ z) : 3 * Q * η < ‖x - w‖ :=
    not_le.1 fun h => Set.disjoint_left.1 (hdisj w hw z hz hne)
      (mem_closedBall_iff_norm.2 h) (mem_closedBall_iff_norm.2 hx.le)
  have hm : joinCutMultiplier ψ Q η roots x = ψ (‖x - z‖ / (Q * η)) := by
    refine Finset.sum_eq_single z (fun w hw hne => ?_) fun h => absurd hz h
    refine hψ.2.2.2 _ ((le_div_iff₀ hQη).2 ?_)
    linarith [hfar w hw hne]
  have hcond : ψ (‖x - z‖ / (Q * η)) ≠ 0 ∨ joinStereo (v x) ≠ y := by
    by_cases h : ψ (‖x - z‖ / (Q * η)) = 0
    swap
    · exact Or.inl h
    refine Or.inr fun hxy => ?_
    have hxz : x ≠ z := by
      rintro rfl
      rw [sub_self, norm_zero, zero_div, hψ.2.2.1 0 zero_le_one] at h
      exact one_ne_zero h
    have := hfar x ((hmem x).2 ⟨hxD, hxy⟩) hxz
    rw [sub_self, norm_zero] at this
    linarith
  have hchart := JoinContCutChart.proof ⟨v x, by simpa using hv.2 x hxR⟩ y η
    (ψ (‖x - z‖ / (Q * η))) hη h2 hcond
  have hn : ‖η⁻¹ • (x - z)‖ / Q = ‖x - z‖ / (Q * η) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_eq_div, div_div, mul_comm]
  rw [cut_one, ite_eq_left hxr, hm, hchart, hn, smul_inv_smul₀ hη.ne', add_sub_cancel]
  rfl

/-- Away from the disks the cut field is north inside the circle of radius `r`. -/
theorem cut_out (hψ : InsertionCutoff ψ) (hrR : r < R) (hv : JoinContRegular R v)
    (hQ : 0 < Q) (hη : 0 < η) (h : JoinContRootDisks v r y η Q roots)
    {x : E2} (hx : ∀ z ∈ roots, 3 * Q * η ≤ ‖x - z‖) :
    joinCutInterior ψ v r y η Q roots 1 x = joinFlattenInterior v r joinNorth x := by
  have hmem := h.1
  have hQη : 0 < Q * η := mul_pos hQ hη
  rw [cut_one, joinFlattenInterior]
  by_cases hxr : ‖x‖ < r
  swap
  · rw [ite_eq_right hxr, ite_eq_right hxr]
  have hm : joinCutMultiplier ψ Q η roots x = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    refine hψ.2.2.2 _ ((le_div_iff₀ hQη).2 ?_)
    linarith [hx w hw]
  rw [ite_eq_left hxr, ite_eq_left hxr, hm]
  by_cases hn : v x = joinNorth
  · rw [hn, JoinContCutTail.mobius_north, JoinContCutTail.mobius_north]
  have hxD : x ∈ joinChartDomain v r := ⟨mem_ball_zero_iff.2 hxr, hn⟩
  have hxR : x ∈ joinContRegion R := Metric.ball_subset_ball (by linarith) hxD.1
  have h2 : v x 2 ≠ 1 := fun h =>
    hn (JoinContInverseBounds.eq_joinNorth_of_apply_two (hv.2 x hxR) h)
  have hxy : joinStereo (v x) ≠ y := by
    intro h
    have := hx x ((hmem x).2 ⟨hxD, h⟩)
    rw [sub_self, norm_zero] at this
    linarith
  have hchart := JoinContCutChart.proof ⟨v x, by simpa using hv.2 x hxR⟩ y η 0 hη h2 (Or.inr hxy)
  rw [hchart, JoinContNearLinear.chart_zero]
  change conjIso (η⁻¹ • (joinStereo (v x) - y)) ≠ 0
  rw [Ne, LinearIsometryEquiv.map_eq_zero_iff, smul_eq_zero, not_or]
  exact ⟨inv_ne_zero hη.ne', sub_ne_zero.2 hxy⟩

end JoinContReplaceLinear
end SigmaModel

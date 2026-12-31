module

public import SigmaModel.Statements.JoinCont.LinearCut
import SigmaModel.Proofs.JoinCont.InverseBounds.Proof
import SigmaModel.Proofs.JoinCont.CutChart.NearLinear
import SigmaModel.Proofs.JoinCont.ReplaceLinear.Chart
import SigmaModel.Proofs.JoinCont.ReplaceLinear.Cut
import SigmaModel.Proofs.JoinCont.ReplaceLinear.Glue

/-! # `JoinContReplaceLinear` (P2:L4129, L4137–4141, C4)
After the reciprocal cut the field is north inside the circle of radius `r` away from the disks
of radius `2 Q η` about the preimages of `y`. On each disk of radius `3 Q η` it is the rational
profile of the reflected finite chart, which is `C¹` close to its linear part for small `η`.
The path interpolates the two on every disk and is stationary elsewhere. The constant of the
linear parts is that of the inverse bounds; it is chosen before `Q` and `ε`.
-/

public section

open Set

namespace SigmaModel
namespace JoinContReplaceLinear

/-- The field which is north inside the circle of radius `r` is regular, since `v` is north
near that circle. -/
private theorem flatten_regular {R r d : ℝ} {v : JoinContField}
    (hv : JoinContRegular R v) (hd : 0 < d) (hcol : ∀ x, |‖x‖ - r| < d → v x = joinNorth)
    (x : E2) (hx : x ∈ joinContRegion R) :
    ContDiffAt ℝ 2 (joinFlattenInterior v r joinNorth) x ∧
      ‖joinFlattenInterior v r joinNorth x‖ = 1 := by
  have hin (w : E2) (hw : ‖w‖ < r) : joinFlattenInterior v r joinNorth w = joinNorth :=
    ite_eq_left hw
  have hfar (w : E2) (hw : r - d < ‖w‖) : joinFlattenInterior v r joinNorth w = v w := by
    by_cases h : ‖w‖ < r
    · rw [hin w h, hcol w (abs_lt.2 ⟨by linarith, by linarith⟩)]
    · exact ite_eq_right h
  refine ⟨?_, ?_⟩
  · by_cases h : r - d < ‖x‖
    · refine (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
        using hfar w hw
    · refine (contDiffAt_const (c := joinNorth)).congr_of_eventuallyEq ?_
      have hxr : ‖x‖ < r := by linarith [not_lt.1 h]
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxr] with w hw
        using hin w hw
  · by_cases h : ‖x‖ < r
    · rw [hin x h]
      simp [joinNorth]
    · rw [joinFlattenInterior, ite_eq_right h]
      exact hv.2 x hx

/-- `JoinContReplaceLinear`, P2:L4129, L4137–4141. -/
theorem _root_.SigmaModel.JoinContReplaceLinear.proof : JoinContReplaceLinear.Stmt := by
  intro ψ hψ R r hr hrR v hv hcol K hK hreg
  obtain ⟨M, ρ, d₁, C, hρ, -, hC, hinv⟩ :=
    JoinContInverseBounds.proof R r hr hrR v hv hcol K hK hreg
  obtain ⟨d, hd, hcol⟩ := hcol
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC, fun Q ε hQ hε => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hε' : 0 < ε / (M + 1) := by positivity
  obtain ⟨δ, hδ, hnl⟩ := JoinContNearLinear.proof ψ hψ C Q (ε / (M + 1)) hC hQ hε'
  refine ⟨min (ρ / Q) (δ / (3 * Q * C)), lt_min (by positivity) (by positivity), ?_⟩
  intro η hη hηle y hy roots hroots
  have hηρ : 4 * Q * η ≤ 4 * ρ := by
    have h := (le_div_iff₀ hQ0).1 (hηle.trans (min_le_left _ _))
    linarith
  have hηδ : 3 * Q * C * η ≤ δ := by
    have h := (le_div_iff₀ (by positivity : 0 < 3 * Q * C)).1 (hηle.trans (min_le_right _ _))
    linarith
  obtain ⟨roots', hcard, hmem, hnear, -, -⟩ := hinv y hy
  obtain rfl : roots' = roots := Finset.ext fun x => (hmem x).trans (hroots.1 x).symm
  -- the enumeration of the roots
  obtain ⟨z, hzinj, hzsurj⟩ : ∃ z : Fin roots'.card → E2,
      Function.Injective z ∧ ∀ x, x ∈ roots' ↔ ∃ i, z i = x := by
    refine ⟨fun i => (roots'.equivFin.symm i : E2),
      Subtype.val_injective.comp roots'.equivFin.symm.injective,
      fun x => ⟨fun hx => ⟨roots'.equivFin ⟨x, hx⟩, by simp⟩, ?_⟩⟩
    rintro ⟨i, rfl⟩
    exact (roots'.equivFin.symm i).2
  have hzmem (i) : z i ∈ roots' := (hzsurj _).2 ⟨i, rfl⟩
  have hroot (i) : z i ∈ joinChartDomain v r ∧ joinStereo (v (z i)) = y :=
    (hmem _).1 (hzmem i)
  have hr3 (i) : Metric.closedBall (z i) (3 * Q * η) ⊆ Metric.ball 0 r :=
    (hroots.2.1 _ (hzmem i)).trans fun _ hx => hx.1
  have hdisj (i j) (hij : i ≠ j) : Disjoint (Metric.closedBall (z i) (3 * Q * η))
      (Metric.closedBall (z j) (3 * Q * η)) :=
    hroots.2.2 _ (hzmem i) _ (hzmem j) (hzinj.ne hij)
  -- the chart on its domain
  have hball : Metric.ball (0 : E2) r ⊆ joinContRegion R := Metric.ball_subset_ball (by linarith)
  have hU : IsOpen (joinChartDomain v r) :=
    (hv.1.continuousOn.mono hball).isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_compl_singleton (x := joinNorth))
  have hF : ContDiffOn ℝ 2 (joinStereo ∘ v) (joinChartDomain v r) := fun x hx =>
    ((JoinContInverseBounds.contDiffAt_joinStereo fun h => hx.2
      (JoinContInverseBounds.eq_joinNorth_of_apply_two (hv.2 x (hball hx.1)) h)).comp x
      (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hball hx.1)))).contDiffWithinAt
  -- the linear parts
  have hlin (i) : ∃ A : E2 ≃L[ℝ] E2,
      (∀ h, A h = joinConj (fderiv ℝ (joinStereo ∘ v) (z i) h)) ∧
      ‖A.toContinuousLinearMap‖ ≤ C ∧ ‖A.symm.toContinuousLinearMap‖ ≤ C := by
    have hb := (hnear _ (hzmem i)).2.1 (z i) (Metric.mem_closedBall_self (by positivity))
    exact exists_linear_part hC0 (hreg y hy _ (hroot i).1 (hroot i).2) hb.1 hb.2.2
  choose A hA hAn hAs using hlin
  -- the families on the disks
  obtain ⟨g, hg⟩ : ∃ g : Fin roots'.card → E2 → E2, g = fun i ξ =>
      joinConj (η⁻¹ • ((joinStereo ∘ v) (z i + η • ξ) - y)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin roots'.card → ℝ → JoinContField, p = fun i t ξ =>
      joinChartProfile (ψ (‖ξ‖ / Q)) ((1 - t) • g i ξ + t • A i ξ) := ⟨_, rfl⟩
  have hch (i) : ContDiffOn ℝ 2 (g i) (Metric.ball 0 (4 * Q)) ∧
      ∀ ξ ∈ Metric.closedBall (0 : E2) (3 * Q), ‖g i ξ - A i ξ‖ ≤ δ * ‖ξ‖ ∧
        ‖fderiv ℝ (g i) ξ - (A i).toContinuousLinearMap‖ ≤ δ := by
    rw [hg]
    exact rescaled_chart hU hF (hroot i).2 hη hQ0 (s := 4 * ρ) (C := C) (hnear _ (hzmem i)).1
      (fun x hx => ((hnear _ (hzmem i)).2.1 x hx).2.1) (A i) (hA i) hηρ hηδ
  have hfam (i) : ContDiffOn ℝ 2 (fun q : ℝ × E2 => p i q.1 q.2)
        (Ioo (-1) 2 ×ˢ Metric.ball 0 (3 * Q)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ ξ ∈ Metric.closedBall (0 : E2) (3 * Q), ‖p i t ξ‖ = 1 ∧
          (2 * Q ≤ ‖ξ‖ → p i t ξ = joinNorth)) ∧
        |joinContEnergy (p i t) (Metric.closedBall 0 (3 * Q)) -
          joinContEnergy (p i 0) (Metric.closedBall 0 (3 * Q))| ≤ ε / (M + 1) := by
    rw [hp]
    exact hnl (A i) (hAn i) (hAs i) _ (hch i).1 (hch i).2
  have hnorth (i t ξ) (h2 : 2 * Q ≤ ‖ξ‖) (h3 : ‖ξ‖ ≤ 3 * Q) (ht : t ∈ Icc (0 : ℝ) 1) :
      p i t ξ = joinNorth :=
    (((hfam i).2 t ht).1 ξ (mem_closedBall_zero_iff.2 h3)).2 h2
  have hev (i) (t) (ht : t ∈ Icc (0 : ℝ) 1) (ξ : E2) (hξ : ‖ξ‖ = 3 * Q) :
      ∀ᶠ w : ℝ × E2 in nhds (t, ξ), p i w.1 w.2 = joinNorth := by
    have h := hnorth i t ξ (by linarith) hξ.le ht
    rw [hp] at h ⊢
    exact eventually_north hψ hQ0 (hch i).1 (A i) hξ h
  -- the glued path
  have hFin (i) (x) (hx : x ∈ Metric.closedBall (z i) (3 * Q * η)) :
      joinFlattenInterior v r joinNorth x = joinNorth :=
    ite_eq_left (mem_ball_zero_iff.1 (hr3 i hx))
  have hflat := flatten_regular hv hd hcol
  have he : (roots'.card : ℝ) * (ε / (M + 1)) ≤ ε := by
    have hM : (roots'.card : ℝ) ≤ M + 1 := by exact_mod_cast hcard.trans (Nat.le_succ M)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm ε]
    exact mul_le_mul_of_nonneg_right hM hε.le
  have hH := glue_homotopy (F := joinFlattenInterior v r joinNorth) (z := z) (q := p)
    hrR hQ0 hη hr3 hdisj (fun x hx => (hflat x hx).1) (fun x hx => (hflat x hx).2) hFin
    (fun i => (hfam i).1) (fun i t ht ξ hξ => (((hfam i).2 t ht).1 ξ hξ).1) hnorth hev
    (fun i t ht => ((hfam i).2 t ht).2) he
  obtain ⟨P, hP⟩ : ∃ P : ℝ → JoinContField,
      P = glue (joinFlattenInterior v r joinNorth) z Q η p := ⟨_, rfl⟩
  rw [← hP] at hH
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hPin (t : ℝ) (i) (x : E2) (hx : ‖x - z i‖ < 3 * Q * η) :
      P t x = p i t (η⁻¹ • (x - z i)) := by
    rw [hP]
    exact glue_in hdisj hx (hFin i x (mem_closedBall_iff_norm.2 hx.le)) t
  have hPout (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E2) (hx : ∀ i, 3 * Q * η ≤ ‖x - z i‖) :
      P t x = joinFlattenInterior v r joinNorth x := by
    rw [hP]
    exact glue_out hη hnorth ht fun i => le_trans (by nlinarith [mul_pos hQ0 hη]) (hx i)
  -- its start is the cut field
  have hP0 : P 0 = joinCutInterior ψ v r y η Q roots' 1 := by
    funext x
    by_cases hdisk : ∃ i, ‖x - z i‖ < 3 * Q * η
    · obtain ⟨i, hi⟩ := hdisk
      rw [hPin 0 i x hi, cut_in hψ hrR hv hQ0 hη hroots (hzmem i) hi, hp, hg]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
    · have hfar (i) : 3 * Q * η ≤ ‖x - z i‖ := not_lt.1 fun h => hdisk ⟨i, h⟩
      rw [hPout 0 h0 x hfar, cut_out hψ hrR hv hQ0 hη hroots]
      intro w hw
      obtain ⟨i, rfl⟩ := (hzsurj w).1 hw
      exact hfar i
  rw [hP0] at hH
  -- its end is the linear family
  refine ⟨z, A, P 1, P, hzinj, hzsurj, fun i => ⟨hAn i, hAs i⟩,
    ⟨hr3, hdisj, fun i x hx => ?_, fun x hx hfar => ?_⟩, hH⟩
  · have hcl : P 1 x = p i 1 (η⁻¹ • (x - z i)) := by
      rw [hP]
      exact glue_closed hQ0 hη hdisj hnorth h1 hx (hFin i x hx)
    rw [hcl, ← chartProfile_eq_insertion ψ Q hη, hp]
    simp only [sub_self, zero_smul, zero_add, one_smul]
  · rw [hPout 1 h1 x fun i => ?_]
    · exact ite_eq_left (mem_ball_zero_iff.1 hx)
    exact le_of_lt (not_le.1 fun h => hfar i (mem_closedBall_iff_norm.2 h))

end JoinContReplaceLinear
end SigmaModel

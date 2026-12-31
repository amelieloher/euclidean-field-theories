module

public import SigmaModel.Statements.JoinCont.Escape
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Algebra.Module.Determinant

/-! # `JoinContSard`
Properness of the finite stereographic chart of a field with a north pole collar, and the Sard
property of its critical values (P2:L4094–4127, C3).

A bound on the chart coordinate keeps the third component of the field away from `1`. Hence the
preimage of a compact set is a closed subset of the closed disk, and the collar keeps it inside
the open disk. The critical values are then closed, and they are null by the equal dimensional
Sard lemma of Mathlib.
-/

public section

open MeasureTheory Set

namespace SigmaModel.JoinContSard

/-- On the unit sphere a bound for the chart coordinate keeps the third component below `1`. -/
private theorem height_le {w : Amb 3} (hw : ‖w‖ = 1) (h2 : w 2 < 1) {M : ℝ}
    (hM : ‖joinStereo w‖ ≤ M) : w 2 ≤ (M ^ 2 - 1) / (M ^ 2 + 1) := by
  have hs : 0 < 1 - w 2 := sub_pos.2 h2
  have hunit : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq w
    rw [hw, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  have hnorm : ‖joinStereo w‖ ^ 2 * (1 - w 2) = 1 + w 2 := by
    have h : ‖(WithLp.toLp 2 ![w 0, w 1] : E2)‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [joinStereo, norm_smul, mul_pow, h, Real.norm_eq_abs, sq_abs]
    field_simp
    linear_combination hunit
  have hsq : ‖joinStereo w‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hle := mul_le_mul_of_nonneg_right hsq hs.le
  rw [le_div_iff₀ (by positivity)]
  linear_combination hle - hnorm

/-- A unit vector other than the north pole has third component below `1`. -/
private theorem height_lt_one {w : Amb 3} (hw : ‖w‖ = 1) (hne : w ≠ joinNorth) : w 2 < 1 := by
  have hunit : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq w
    rw [hw, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]) fun h => hne ?_
  rw [h] at hunit
  have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  ext i
  fin_cases i <;> simp [joinNorth, h0, h1, h]

/-- The chart is smooth away from the plane of the north pole. -/
private theorem stereo_contDiffAt {w : Amb 3} (hw : w 2 ≠ 1) :
    ContDiffAt ℝ 2 joinStereo w := by
  have h2 : ContDiff ℝ 2 (fun z : Amb 3 => z 2) := by fun_prop
  have hpair : ContDiff ℝ 2 (fun z : Amb 3 => (WithLp.toLp 2 ![z 0, z 1] : E2)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact ((contDiffAt_const.sub h2.contDiffAt).inv (sub_ne_zero.2 hw.symm)).smul hpair.contDiffAt

/-- The closed disk of radius `r` lies in the region of regularity. -/
private theorem disk_subset {R r : ℝ} (hrR : r < R) :
    Metric.closedBall (0 : E2) r ⊆ joinContRegion R :=
  Metric.closedBall_subset_ball (by linarith)

/-- The finite chart domain is open. -/
private theorem domain_isOpen {R r : ℝ} (hrR : r < R) {v : JoinContField}
    (hv : JoinContRegular R v) : IsOpen (joinChartDomain v r) :=
  (hv.1.continuousOn.mono
    (Metric.ball_subset_closedBall.trans (disk_subset hrR))).isOpen_inter_preimage
    Metric.isOpen_ball isOpen_ne

/-- The field in the chart is twice continuously differentiable on the chart domain. -/
private theorem chart_contDiffOn {R r : ℝ} (hrR : r < R) {v : JoinContField}
    (hv : JoinContRegular R v) : ContDiffOn ℝ 2 (joinStereo ∘ v) (joinChartDomain v r) := by
  intro x hx
  have hxR : x ∈ joinContRegion R := disk_subset hrR (Metric.ball_subset_closedBall hx.1)
  have hvx : ContDiffAt ℝ 2 v x := hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxR)
  exact ((stereo_contDiffAt (height_lt_one (hv.2 x hxR) hx.2).ne).comp x hvx).contDiffWithinAt

/-- The collar makes the preimage of a compact set in the finite chart compact. -/
private theorem preimage_isCompact {R r : ℝ} (hrR : r < R) {v : JoinContField}
    (hv : JoinContRegular R v)
    (hcol : ∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth)
    {K : Set E2} (hK : IsCompact K) :
    IsCompact (joinChartDomain v r ∩ (joinStereo ∘ v) ⁻¹' K) := by
  obtain ⟨d, hd, hcol⟩ := hcol
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (M ^ 2 - 1) / (M ^ 2 + 1) := ⟨_, rfl⟩
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by positivity)]
    linarith
  set A : Set E2 := Metric.closedBall 0 r ∩ (fun x => v x 2) ⁻¹' Iic c with hA
  have hvA : ContinuousOn v (Metric.closedBall (0 : E2) r) :=
    hv.1.continuousOn.mono (disk_subset hrR)
  have hAclosed : IsClosed A :=
    ((show Continuous (fun z : Amb 3 => z 2) by fun_prop).comp_continuousOn
      hvA).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  have hgA : ContinuousOn (joinStereo ∘ v) A := by
    intro x hx
    have hne : v x 2 ≠ 1 := (lt_of_le_of_lt hx.2 hc1).ne
    exact (stereo_contDiffAt hne).continuousAt.comp_continuousWithinAt
      ((hvA x hx.1).mono inter_subset_left)
  have heq : joinChartDomain v r ∩ (joinStereo ∘ v) ⁻¹' K = A ∩ (joinStereo ∘ v) ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      have hxr := Metric.ball_subset_closedBall hx.1
      have hunit := hv.2 x (disk_subset hrR hxr)
      refine ⟨⟨hxr, ?_⟩, hxK⟩
      rw [mem_preimage, mem_Iic, hc]
      exact height_le hunit (height_lt_one hunit hx.2) (hM _ hxK)
    · rintro ⟨⟨hxr, hxc⟩, hxK⟩
      have hne : v x ≠ joinNorth := by
        intro h
        have h1 : v x 2 = 1 := by simp [h, joinNorth]
        rw [mem_preimage, mem_Iic, h1] at hxc
        exact hxc.not_gt hc1
      refine ⟨⟨?_, hne⟩, hxK⟩
      rw [mem_closedBall_zero_iff] at hxr
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne hxr fun h => hne (hcol x ?_)
      rwa [h, sub_self, abs_zero]
  rw [heq]
  exact ((isCompact_closedBall (0 : E2) r).inter_right
    hAclosed).of_isClosed_subset (hgA.preimage_isClosed_of_isClosed hAclosed hK.isClosed)
      (fun x hx => ⟨hx.1.1, hx.1⟩)

/-- The critical values are the image of the critical points of the chart. -/
private theorem critical_eq_image (v : JoinContField) (r : ℝ) :
    {y | ¬ JoinContRegularValue v r y} = (joinStereo ∘ v) ''
      {x ∈ joinChartDomain v r | (fderiv ℝ (joinStereo ∘ v) x).det = 0} := by
  ext y
  simp only [JoinContRegularValue, mem_ofPred_eq, not_forall, not_not, mem_image,
    ContinuousLinearMap.det, Function.comp_apply]
  exact ⟨fun ⟨x, hx, hy, h⟩ => ⟨x, ⟨hx, h⟩, hy⟩, fun ⟨x, ⟨hx, h⟩, hy⟩ => ⟨x, hx, hy, h⟩⟩

/-- Properness of the finite chart, and the critical values are closed and null. -/
theorem proof : JoinContSard.Stmt := by
  intro R r _ hrR v hv hcol
  have hcompact (K : Set E2) (hK : IsCompact K) := preimage_isCompact hrR hv hcol hK
  have hg := chart_contDiffOn hrR hv
  have hopen := domain_isOpen hrR hv
  refine ⟨hcompact, ?_, ?_⟩
  · rw [critical_eq_image]
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨S, hS⟩ : ∃ S : Set E2,
        S = joinChartDomain v r ∩ (joinStereo ∘ v) ⁻¹' Metric.closedBall y 1 := ⟨_, rfl⟩
    have hScompact : IsCompact S := hS ▸ hcompact _ (isCompact_closedBall y 1)
    have hSsub : S ⊆ joinChartDomain v r := hS ▸ inter_subset_left
    have hdet : ContinuousOn (fun x => (fderiv ℝ (joinStereo ∘ v) x).det) S :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hg.continuousOn_fderiv_of_isOpen hopen (by simp)).mono hSsub)
    have hT : IsCompact (S ∩ (fun x => (fderiv ℝ (joinStereo ∘ v) x).det) ⁻¹' {0}) :=
      hScompact.of_isClosed_subset
        (hdet.preimage_isClosed_of_isClosed hScompact.isClosed isClosed_singleton)
        inter_subset_left
    have himage := hT.image_of_continuousOn
      (hg.continuousOn.mono (inter_subset_left.trans hSsub))
    have hmem : y ∈ closure ((joinStereo ∘ v) ''
        (S ∩ (fun x => (fderiv ℝ (joinStereo ∘ v) x).det) ⁻¹' {0})) := by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨z, ⟨hzU, hzb⟩, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hy _
        (Filter.inter_mem hU (Metric.closedBall_mem_nhds y one_pos))
      exact ⟨_, hzU, x, ⟨hS ▸ ⟨hx.1, hzb⟩, hx.2⟩, rfl⟩
    rw [himage.isClosed.closure_eq] at hmem
    refine image_mono ?_ hmem
    exact fun x hx => ⟨hSsub hx.1, hx.2⟩
  · rw [critical_eq_image]
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ (joinStereo ∘ v)) (fun x hx => ?_) (fun x hx => hx.2)
    exact ((hg.contDiffAt (hopen.mem_nhds hx.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt

end SigmaModel.JoinContSard

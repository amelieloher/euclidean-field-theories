module

public import SigmaModel.Statements.JoinCont.LinearCut
public import SigmaModel.Proofs.JoinCont.InverseBounds.Proof
public import SigmaModel.Proofs.JoinCont.TailDecay.Chart

/-! # `JoinContTailDecay` (P2:L4131–4135, C4)

Uniform bounds in the reciprocal chart. Near a preimage we use the finite chart
and Euclidean inversion. Off those disks the cancelled reciprocal formula has
uniform bounds on a compact set that includes the north pole.
-/

public section

open Set Filter Topology

namespace SigmaModel.JoinContTailDecay

private theorem third_le_one {w : Amb 3} (hw : ‖w‖ = 1) : w 2 ≤ 1 := by
  calc
    w 2 ≤ ‖w 2‖ := le_abs_self _
    _ ≤ 1 := hw ▸ PiLp.norm_apply_le w 2

private theorem denom_pos_of_separation {d : ℝ} (hd : 0 < d) {y : E2} {w : Amb 3}
    (hw : ‖w‖ = 1) (hsep : d ^ 2 * (1 - w 2) ≤ halfSpaceMobiusDenom y 0 w) :
    0 < halfSpaceMobiusDenom y 0 w := by
  rcases (third_le_one hw).lt_or_eq with hlt | heq
  · exact lt_of_lt_of_le (mul_pos (pow_pos hd 2) (sub_pos.mpr hlt)) hsep
  · rw [JoinContInverseBounds.eq_joinNorth_of_apply_two hw heq, denom_zero_north]
    norm_num

private theorem compact_bounds {K : Set E2} (hK : IsCompact K) {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ w : Amb 3, ‖w‖ = 1 →
      d ^ 2 * (1 - w 2) ≤ halfSpaceMobiusDenom y 0 w →
      ‖reciprocalCore (y, w)‖ ≤ B ∧ ‖fderiv ℝ reciprocalCore (y, w)‖ ≤ B := by
  let A : Set (E2 × Amb 3) := {p | d ^ 2 * (1 - p.2 2) ≤ halfSpaceMobiusDenom p.1 0 p.2}
  let U : Set (E2 × Amb 3) := {p | 0 < halfSpaceMobiusDenom p.1 0 p.2}
  let S := (K ×ˢ Metric.sphere (0 : Amb 3) 1) ∩ A
  have hA : IsClosed A := isClosed_le
    (continuous_const.mul (continuous_const.sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd)))
    contDiff_denom_zero.continuous
  have hU : IsOpen U := isOpen_lt continuous_const contDiff_denom_zero.continuous
  have hS : IsCompact S := (hK.prod (isCompact_sphere _ _)).inter_right hA
  have hSU : S ⊆ U := fun p hp =>
    denom_pos_of_separation hd (by simpa [Metric.mem_sphere] using hp.1.2) hp.2
  have hcont : ContinuousOn (fun p => ‖reciprocalCore p‖ + ‖fderiv ℝ reciprocalCore p‖) U :=
    contDiffOn_reciprocalCore.continuousOn.norm.add
      (contDiffOn_reciprocalCore.continuousOn_fderiv_of_isOpen hU le_rfl).norm
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hcont.mono hSU)
  refine ⟨max B 0, le_max_right _ _, fun y hy w hw hsep => ?_⟩
  have hp : (y, w) ∈ S := ⟨⟨hy, by simpa [Metric.mem_sphere] using hw⟩, hsep⟩
  have hb := (hB (y, w) hp).trans (le_max_left B 0)
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hb
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hb,
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) hb⟩

private theorem core_hasFDerivAt {v : JoinContField} {x : E2} {y : E2}
    (hv : DifferentiableAt ℝ v x) (hy : 0 < halfSpaceMobiusDenom y 0 (v x)) :
    HasFDerivAt (fun z => reciprocalCore (y, v z))
      ((fderiv ℝ reciprocalCore (y, v x)).comp
        ((ContinuousLinearMap.inr ℝ E2 (Amb 3)).comp (fderiv ℝ v x))) x := by
  have hU : IsOpen {p : E2 × Amb 3 | 0 < halfSpaceMobiusDenom p.1 0 p.2} :=
    isOpen_lt continuous_const contDiff_denom_zero.continuous
  have hcont := contDiffOn_reciprocalCore.contDiffAt (hU.mem_nhds (x := (y, v x)) hy)
  have hc := (hcont.differentiableAt one_ne_zero).hasFDerivAt
  have hp : HasFDerivAt (fun z => (y, v z))
      ((ContinuousLinearMap.inr ℝ E2 (Amb 3)).comp (fderiv ℝ v x)) x := by
    have he : (ContinuousLinearMap.inr ℝ E2 (Amb 3)).comp (fderiv ℝ v x) =
        (0 : E2 →L[ℝ] E2).prod (fderiv ℝ v x) := by
      ext u <;> rfl
    rw [he]
    exact (hasFDerivAt_const y x).prodMk hv.hasFDerivAt
  exact hc.comp x hp

private theorem norm_fderiv_core_comp {v : JoinContField} {x : E2} {y : E2}
    (hv : DifferentiableAt ℝ v x) (hy : 0 < halfSpaceMobiusDenom y 0 (v x)) :
    ‖fderiv ℝ (fun z => reciprocalCore (y, v z)) x‖ ≤
      ‖fderiv ℝ reciprocalCore (y, v x)‖ * ‖fderiv ℝ v x‖ := by
  rw [(core_hasFDerivAt hv hy).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)))

private theorem inversion_bounds_at {v : JoinContField} {x y : E2}
    (hv : DifferentiableAt ℝ v x) (hunit : ∀ᶠ z in nhds x, ‖v z‖ = 1)
    (hthird : v x 2 ≠ 1) (hroot : joinStereo (v x) ≠ y) :
    ‖reciprocalCore (y, v x)‖ = ‖joinStereo (v x) - y‖⁻¹ ∧
      ‖fderiv ℝ (fun z => reciprocalCore (y, v z)) x‖ ≤
        (‖joinStereo (v x) - y‖ ^ 2)⁻¹ * ‖fderiv ℝ (joinStereo ∘ v) x‖ := by
  have hF := ((JoinContInverseBounds.contDiffAt_joinStereo hthird).differentiableAt
    (by norm_num)).comp x hv
  have hg := hF.sub_const y
  have hthird' : ∀ᶠ z in nhds x, v z 2 ≠ 1 :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousAt).comp
      hv.continuousAt).eventually_ne hthird
  have he : (fun z => reciprocalCore (y, v z)) =ᶠ[nhds x]
      (fun z => conjIso (EuclideanGeometry.inversion 0 1 (joinStereo (v z) - y))) := by
    filter_upwards [hunit, hthird', hF.continuousAt.eventually_ne hroot] with z hu ht hr
    exact reciprocalCore_eq_inversion hu ht y hr
  rw [he.eq_of_nhds, he.fderiv_eq]
  have hinv := reflectedInversion_bounds hg (sub_ne_zero.mpr hroot)
  rw [fderiv_sub_const] at hinv
  exact hinv

private theorem near_bounds {v : JoinContField} {x y z : E2} {I : ℝ}
    (hv : DifferentiableAt ℝ v x) (hunit : ∀ᶠ u in nhds x, ‖v u‖ = 1)
    (hthird : v x 2 ≠ 1) (hxz : x ≠ z) (hI : 0 < I)
    (hdist : ‖x - z‖ / I ≤ ‖joinStereo (v x) - y‖)
    (hderiv : ‖fderiv ℝ (joinStereo ∘ v) x‖ ≤ I) :
    ‖reciprocalCore (y, v x)‖ ≤ I * ‖x - z‖⁻¹ ∧
      ‖fderiv ℝ (fun u => reciprocalCore (y, v u)) x‖ ≤ I ^ 3 * (‖x - z‖ ^ 2)⁻¹ := by
  have hxz' := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hdist' : 0 < ‖x - z‖ / I := div_pos hxz' hI
  have hpos := hdist'.trans_le hdist
  have hroot : joinStereo (v x) ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hpos)
  obtain ⟨hval, hdiff⟩ := inversion_bounds_at hv hunit hthird hroot
  have hinv := (inv_le_inv₀ hpos hdist').mpr hdist
  rw [inv_div, div_eq_mul_inv] at hinv
  refine ⟨hval.le.trans hinv, hdiff.trans ?_⟩
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2
  rw [inv_pow, mul_pow, inv_pow] at hsq
  calc
    _ ≤ (I ^ 2 * (‖x - z‖ ^ 2)⁻¹) * I :=
      mul_le_mul hsq hderiv (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem scaled_core_at {v : JoinContField} {x y : E2}
    (hv : DifferentiableAt ℝ v x) (hunit : ∀ᶠ z in nhds x, ‖v z‖ = 1)
    (hy : 0 < halfSpaceMobiusDenom y 0 (v x)) {η : ℝ} (hη : 0 < η) :
    let q := fun z => halfSpaceMobius y η (v z)
    0 < 1 + q x 2 ∧ ‖joinReciprocal (q x)‖ = η * ‖reciprocalCore (y, v x)‖ ∧
      ‖fderiv ℝ (fun z => joinReciprocal (q z)) x‖ =
        η * ‖fderiv ℝ (fun z => reciprocalCore (y, v z)) x‖ := by
  dsimp only
  have hp : ContinuousAt (fun z => halfSpaceMobiusDenom y 0 (v z)) x :=
    contDiff_denom_zero.continuous.continuousAt.comp (continuousAt_const.prodMk hv.continuousAt)
  have he : (fun z => joinReciprocal (halfSpaceMobius y η (v z))) =ᶠ[nhds x]
      (fun z => η • reciprocalCore (y, v z)) := by
    filter_upwards [hunit, continuousAt_const.eventually_lt hp hy] with z hz hpos
    exact (reciprocal_mobius_eq y η (v z) hpos (third_le_one hz)).2
  refine ⟨(reciprocal_mobius_eq y η (v x) hy (third_le_one hunit.self_of_nhds)).1, ?_, ?_⟩
  · rw [he.eq_of_nhds, norm_smul, Real.norm_of_nonneg hη.le]
  · rw [he.fderiv_eq, fderiv_fun_const_smul (core_hasFDerivAt hv hy).differentiableAt,
      norm_smul, Real.norm_of_nonneg hη.le]

private theorem field_deriv_bound {R r : ℝ} (hr : r < R) {v : JoinContField}
    (hv : JoinContRegular R v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.ball (0 : E2) r, ‖fderiv ℝ v x‖ ≤ L := by
  have hsub : Metric.closedBall (0 : E2) r ⊆ joinContRegion R :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont := hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball one_le_two
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E2) r).exists_bound_of_continuousOn
    (hcont.mono hsub)
  exact ⟨max L 0, le_max_right _ _, fun x hx =>
    (hL x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)⟩

end SigmaModel.JoinContTailDecay

namespace SigmaModel

open JoinContTailDecay in
/-- Uniform reciprocal decay off the finite preimages, including an empty preimage. -/
theorem JoinContTailDecay.proof : JoinContTailDecay.Stmt := by
  classical
  intro R r hr hrR v hv hcollar K hK hreg
  obtain ⟨_, ρ, d, I, hρ, hd, hI, hInv⟩ :=
    JoinContInverseBounds.proof R r hr hrR v hv hcollar K hK hreg
  obtain ⟨B, hB, hCompact⟩ := compact_bounds hK hd
  obtain ⟨L, _, hField⟩ := field_deriv_bound hrR hv
  let C := max (max I (I ^ 3)) (max B (B * L))
  have hIC : I ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hI3C : I ^ 3 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBLC : B * L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hIpos := zero_lt_one.trans_le hI
  have hC := hIpos.trans_le hIC
  refine ⟨C, hC, fun y hy roots hroots η hη x hx hxroot => ?_⟩
  obtain ⟨roots', _, hroots', hNear, _, hFar⟩ := hInv y hy
  have heq : roots' = roots := Finset.ext fun z => (hroots' z).trans (hroots z).symm
  subst roots'
  have hsub : Metric.ball (0 : E2) r ⊆ joinContRegion R := Metric.ball_subset_ball (by linarith)
  have hopen : IsOpen (joinContRegion R) := Metric.isOpen_ball
  have hnhds := hopen.mem_nhds (hsub hx)
  have hvx := (hv.1.contDiffAt hnhds).differentiableAt (by norm_num)
  have hunit : ∀ᶠ z in nhds x, ‖v z‖ = 1 := by
    filter_upwards [hnhds] with z hz using hv.2 z hz
  have hthird (hn : v x ≠ joinNorth) : v x 2 ≠ 1 := fun h =>
    hn (JoinContInverseBounds.eq_joinNorth_of_apply_two hunit.self_of_nhds h)
  have hD : 0 < halfSpaceMobiusDenom y 0 (v x) := by
    by_cases hn : v x = joinNorth
    · rw [hn, denom_zero_north]
      norm_num
    · have hf : joinStereo (v x) ≠ y := fun he => hxroot ((hroots x).2 ⟨⟨hx, hn⟩, he⟩)
      rw [denom_zero_eq hunit.self_of_nhds (hthird hn)]
      exact mul_pos (sub_pos.mpr (lt_of_le_of_ne (third_le_one hunit.self_of_nhds) (hthird hn)))
        (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hf)) 2)
  have hb :
      ‖reciprocalCore (y, v x)‖ ≤ C * (1 + ∑ u ∈ roots, ‖x - u‖⁻¹) ∧
      ‖fderiv ℝ (fun z => reciprocalCore (y, v z)) x‖ ≤
        C * (1 + ∑ u ∈ roots, (‖x - u‖ ^ 2)⁻¹) := by
    by_cases h : ∃ z ∈ roots, dist x z ≤ ρ
    · obtain ⟨z, hz, hxz⟩ := h
      have hzloc := hNear z hz
      have hx₄ : x ∈ Metric.closedBall z (4 * ρ) :=
        Metric.mem_closedBall.mpr (hxz.trans (by linarith))
      obtain ⟨hval, hdiff⟩ := near_bounds hvx hunit (hthird (hzloc.1 hx₄).2)
        (fun e => hxroot (e ▸ hz)) hIpos (hzloc.2.2 x hxz) (hzloc.2.1 x hx₄).1
      have hs : ‖x - z‖⁻¹ ≤ ∑ u ∈ roots, ‖x - u‖⁻¹ :=
        Finset.single_le_sum (fun u _ => inv_nonneg.mpr (norm_nonneg (x - u))) hz
      have hs₂ : (‖x - z‖ ^ 2)⁻¹ ≤ ∑ u ∈ roots, (‖x - u‖ ^ 2)⁻¹ :=
        Finset.single_le_sum (fun u _ => inv_nonneg.mpr (sq_nonneg ‖x - u‖)) hz
      exact ⟨hval.trans (mul_le_mul hIC (hs.trans (le_add_of_nonneg_left zero_le_one))
        (inv_nonneg.mpr (norm_nonneg _)) hC.le),
        hdiff.trans (mul_le_mul hI3C (hs₂.trans (le_add_of_nonneg_left zero_le_one))
          (inv_nonneg.mpr (sq_nonneg _)) hC.le)⟩
    · have hsep : d ^ 2 * (1 - v x 2) ≤ halfSpaceMobiusDenom y 0 (v x) := by
        by_cases hn : v x = joinNorth
        · rw [hn, denom_zero_north]
          simp [joinNorth]
        have hf := hFar x ⟨hx, hn⟩ (fun z hz => le_of_not_ge (fun hzx => h ⟨z, hz, hzx⟩))
        rw [denom_zero_eq hunit.self_of_nhds (hthird hn), mul_comm (1 - v x 2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hf 2)
          (sub_nonneg.mpr (third_le_one hunit.self_of_nhds))
      obtain ⟨hval, hdiff⟩ := hCompact y hy (v x) hunit.self_of_nhds hsep
      have hs : 0 ≤ ∑ u ∈ roots, ‖x - u‖⁻¹ :=
        Finset.sum_nonneg (fun u _ => inv_nonneg.mpr (norm_nonneg (x - u)))
      have hs₂ : 0 ≤ ∑ u ∈ roots, (‖x - u‖ ^ 2)⁻¹ :=
        Finset.sum_nonneg (fun u _ => inv_nonneg.mpr (sq_nonneg ‖x - u‖))
      have hdif := (norm_fderiv_core_comp hvx hD).trans
        (mul_le_mul hdiff (hField x hx) (norm_nonneg _) hB)
      exact ⟨hval.trans (hBC.trans (le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hs))),
        hdif.trans (hBLC.trans (le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hs₂)))⟩
  obtain ⟨hpos, hscale, hdiffscale⟩ := scaled_core_at hvx hunit hD hη
  refine ⟨hpos, ?_, ?_⟩
  · rw [hscale, mul_comm C η, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb.1 hη.le
  · rw [hdiffscale, mul_comm C η, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb.2 hη.le

end SigmaModel

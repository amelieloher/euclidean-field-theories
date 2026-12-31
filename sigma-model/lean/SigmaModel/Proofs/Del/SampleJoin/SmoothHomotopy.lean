module

public import SigmaModel.Defs.JoinCont.Path
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact

/-!
# Smooth profile homotopies used by DelSampleJoin

Jointly smooth cutoff and translation paths on a buffered disk have the spatial
continuity and finite time speed required in P2:L4509–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set

/-- Construct a continuum homotopy from a jointly smooth family on an open time
neighborhood and a buffered spatial region. -/
theorem joinContHomotopy_of_jointSmooth {R cap : ℝ} {S : Set E2}
    {J : Set ℝ} (hJ : IsOpen J) (htJ : Icc (0 : ℝ) 1 ⊆ J)
    {F : ℝ × E2 → Amb 3}
    (hF : ContDiffOn ℝ 2 F (J ×ˢ joinContRegion (R + 1)))
    (hunit : ∀ (a : ℝ), a ∈ Icc (0 : ℝ) 1 → ∀ x ∈ joinContRegion R, ‖F (a, x)‖ = 1)
    (hoff : ∀ a ∈ Icc (0 : ℝ) 1, EqOn (fun x => F (a, x)) (fun x => F (0, x)) Sᶜ)
    (he : ∀ a ∈ Icc (0 : ℝ) 1, joinContEnergy (fun x => F (a, x)) (joinContDisk R) ≤ cap) :
    JoinContHomotopy R S cap (fun x => F (0, x)) (fun x => F (1, x)) (fun a x => F (a, x)) := by
  have hopen : IsOpen (J ×ˢ joinContRegion (R + 1)) := hJ.prod Metric.isOpen_ball
  have hregion : joinContRegion R ⊆ joinContRegion (R + 1) :=
    Metric.ball_subset_ball (by linarith)
  have hs : Icc (0 : ℝ) 1 ×ˢ joinContRegion R ⊆ J ×ˢ joinContRegion (R + 1) :=
    prod_mono htJ hregion
  have hs' : Icc (0 : ℝ) 1 ×ˢ joinContDisk (R + 2) ⊆ J ×ˢ joinContRegion (R + 1) :=
    prod_mono htJ (Metric.closedBall_subset_ball (by linarith))
  have hAt (x : ℝ × E2) (hx : x ∈ J ×ˢ joinContRegion (R + 1)) : ContDiffAt ℝ 2 F x :=
    (hF x hx).contDiffAt (hopen.mem_nhds hx)
  let inr : E2 →L[ℝ] ℝ × E2 := (0 : E2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E2)
  have hder (x : ℝ × E2) (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ joinContRegion R) :
      fderiv ℝ (fun y => F (x.1, y)) x.2 = (fderiv ℝ F x).comp inr := by
    have hf := ((hAt x (hs hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hg : HasFDerivAt (fun y : E2 => (x.1, y)) inr x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have hf' : HasFDerivAt F (fderiv ℝ F x) ((fun y : E2 => (x.1, y)) x.2) := hf
    exact (hf'.comp x.2 hg).fderiv
  have hdf := hF.continuousOn_fderiv_of_isOpen hopen (by norm_num : (1 : WithTop ENat) ≤ 2)
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ joinContDisk (R + 2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := (hcompact.image_of_continuousOn (hdf.norm.mono hs')).bddAbove
  refine ⟨rfl, rfl, ?_, hF.continuousOn.mono hs, ?_, max 0 K, le_max_left _ _, ?_⟩
  · intro a ha
    have hread : ContDiffOn ℝ 2 (fun x : E2 => (a, x)) (joinContRegion R) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    exact ⟨⟨hF.comp hread (fun x hx => ⟨htJ ha, hregion hx⟩), hunit a ha⟩, hoff a ha, he a ha⟩
  · let hcon := (ContinuousLinearMap.compL ℝ E2 (ℝ × E2) (Amb 3)).flip inr
    refine (hcon.continuous.comp_continuousOn (hdf.mono hs)).congr ?_
    intro x hx
    simpa only [hcon, Function.comp_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply] using hder x hx
  · intro a ha b hb x hx
    have hx' : x ∈ joinContDisk (R + 2) := Metric.ball_subset_closedBall hx
    have hbound (z : ℝ × E2) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ joinContDisk (R + 2)) :
        ‖fderiv ℝ F z‖ ≤ max 0 K := (hK (mem_image_of_mem _ hz)).trans (le_max_right _ _)
    have hc : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ joinContDisk (R + 2)) :=
      (convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : E2) (R + 2))
    have hdiff (z : ℝ × E2) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ joinContDisk (R + 2)) :
        DifferentiableAt ℝ F z := (hAt z (hs' hz)).differentiableAt (by norm_num)
    have hb' : (b, x) ∈ Icc (0 : ℝ) 1 ×ˢ joinContDisk (R + 2) := ⟨hb, hx'⟩
    have ha' : (a, x) ∈ Icc (0 : ℝ) 1 ×ˢ joinContDisk (R + 2) := ⟨ha, hx'⟩
    have hn := hc.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hb' ha'
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      Real.norm_eq_abs, max_eq_left (abs_nonneg (a - b))] using hn

end SigmaModel.DelSampleJoin



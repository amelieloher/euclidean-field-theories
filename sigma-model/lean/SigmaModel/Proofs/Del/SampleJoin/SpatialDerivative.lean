module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Spatial derivative of a jointly smooth family in DelSampleJoin

The spatial derivative is the joint derivative on vectors with zero parameter
component. This provides compact-family uniformity for P2:L4509–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set

variable {T X Y : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem spatial_fderiv_continuousOn {J : Set (T × X)} (hJ : IsOpen J)
    {F : T × X → Y} (hF : ContDiffOn ℝ 2 F J) :
    ContinuousOn (fun p => fderiv ℝ (fun x => F (p.1, x)) p.2) J := by
  let inr : X →L[ℝ] T × X := (0 : X →L[ℝ] T).prod (ContinuousLinearMap.id ℝ X)
  let comp := (ContinuousLinearMap.compL ℝ X (T × X) Y).flip inr
  have hc := hF.continuousOn_fderiv_of_isOpen hJ (by norm_num : (1 : WithTop ENat) ≤ 2)
  refine (comp.continuous.comp_continuousOn hc).congr ?_
  intro p hp
  have hread : HasFDerivAt (fun x : X => (p.1, x)) inr p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hd := ((hF p hp).contDiffAt (hJ.mem_nhds hp)).differentiableAt (by norm_num)
  have hd' : HasFDerivAt F (fderiv ℝ F p) ((fun x : X => (p.1, x)) p.2) :=
    hd.hasFDerivAt
  exact (hd'.comp p.2 hread).fderiv

end SigmaModel.DelSampleJoin

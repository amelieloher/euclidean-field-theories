module

public import SigmaModel.Proofs.Obs.EdgeMap.KernelEstimates
public import SigmaModel.Proofs.Obs.EdgeMap.RawUniform

/-! The edge map averaged over turns and the mirror pair, L984, L6699–L6704. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

noncomputable def finalMap (A : ℕ → ℝ) (F : FormClass) (c B : ℝ)
    (g : StepGrid) (β β' : EdgeCoef) : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
  mean (turnAverage g (rawChosen A F c B g β β'))
    (mirrorPull (turnAverage g.swapGrid (rawChosen A F c B g.swapGrid β.swap β'.swap)))

theorem finalMap_mirror (g : StepGrid) (β β' : EdgeCoef) (e f : EdgeOf Lattice) :
    finalMap A F c B g.swapGrid β.swap β'.swap (swapEdge e) (swapEdge f) =
      finalMap A F c B g β β' e f := by
  simp only [finalMap,mean,mirrorPull_apply,swapGrid_twice,ObsEdgeLift.swap_swap,
    swapEdge_twice,add_comm]

theorem finalMap_turn (g : StepGrid) (β β' : EdgeCoef) (e f : EdgeOf Lattice) :
    finalMap A F c B g β β' ((turnEdge e).1+g.offset,(turnEdge e).2) (turnEdge f) =
      turnSign e.2*turnSign f.2*finalMap A F c B g β β' e f := by
  let K := turnAverage g (rawChosen A F c B g β β')
  let L := turnAverage g.swapGrid (rawChosen A F c B g.swapGrid β.swap β'.swap)
  have hK := turnAverage_fixed g (rawChosen A F c B g β β')
  have hL := mirror_turn_fixed
    (turnAverage_fixed g.swapGrid (rawChosen A F c B g.swapGrid β.swap β'.swap))
  have h : turnPull g (mean K (mirrorPull L)) = mean K (mirrorPull L) := by
    rw [show turnPull g (mean K (mirrorPull L)) =
      mean (turnPull g K) (turnPull g (mirrorPull L)) from signedPull_mean _ _ _ _]
    exact congrArg₂ mean hK hL
  have hh := congrFun (congrFun h e) f
  rw [turnPull_apply] at hh
  change turnSign e.2*turnSign f.2*
    finalMap A F c B g β β' ((turnEdge e).1+g.offset,(turnEdge e).2) (turnEdge f) =
      finalMap A F c B g β β' e f at hh
  have h1 := (edgeTurn 0).sign_sq e
  have h2 := (edgeTurn 0).sign_sq f
  change turnSign e.2*turnSign e.2=1 at h1
  change turnSign f.2*turnSign f.2=1 at h2
  calc
    _ = (turnSign e.2*turnSign e.2)*(turnSign f.2*turnSign f.2)*_ := by rw [h1,h2,one_mul,one_mul]
    _ = _ := by rw [← hh]; ring

theorem rawChosen_covariant (H : Input A F c B) :
    BlockCovariant H.g (rawChosen A F c B H.g H.β H.β') := by
  rw [rawChosen_eq H]
  exact H.raw_translate H.inv

theorem finalMap_covariant (H : Input A F c B) :
    BlockCovariant H.g (finalMap A F c B H.g H.β H.β') :=
  ((rawChosen_covariant H).turnAverage).mean
    ((rawChosen_covariant H.swap).turnAverage.mirror)

theorem finalMap_equations (H : Input A F c B) (hc : 0 ≤ c)
    (h : MapEquations H (rawChosen A F c B H.g H.β H.β'))
    (h' : MapEquations H.swap (rawChosen A F c B H.swap.g H.swap.β H.swap.β')) :
    MapEquations H (finalMap A F c B H.g H.β H.β') :=
  (h.turnAverage hc).mean hc (h'.turnAverage hc).mirror

theorem finalMap_estimate (H : Input A F c B) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : MapEstimate H.g (rawChosen A F c B H.g H.β H.β') a M)
    (h' : MapEstimate H.swap.g (rawChosen A F c B H.swap.g H.swap.β H.swap.β') a M) :
    MapEstimate H.g (finalMap A F c B H.g H.β H.β') a (M*Real.exp (3*a)^3) :=
  (h.turnAverage H.grid.lawful ha hM).mean
    (h'.turnAverage H.swap.grid.lawful ha hM).mirror

theorem finalMap_diff (H K : Input A F c B) (hg : H.g=K.g) {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ValueEstimate H.g (fun e f => rawChosen A F c B H.g H.β H.β' e f -
      rawChosen A F c B K.g K.β K.β' e f) a M)
    (h' : ValueEstimate H.swap.g (fun e f => rawChosen A F c B H.swap.g H.swap.β H.swap.β' e f -
      rawChosen A F c B K.swap.g K.swap.β K.swap.β' e f) a M) :
    ValueEstimate H.g (fun e f => finalMap A F c B H.g H.β H.β' e f -
      finalMap A F c B K.g K.β K.β' e f) a (M*Real.exp (2*a)^3) := by
  have h1 := h.turnAverage H.grid.lawful ha hM
  have h2 := h'.turnAverage H.swap.grid.lawful ha hM
  rw [turnAverage_sub] at h1 h2
  have h3 := h2.mirror
  rw [mirrorPull_sub] at h3
  have h4 := h1.mean h3
  rw [mean_sub] at h4
  simpa only [finalMap,← hg,Input.swap] using h4

end SigmaModel.ObsEdgeMap

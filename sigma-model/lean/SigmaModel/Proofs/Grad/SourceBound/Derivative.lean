module

public import SigmaModel.Proofs.Grad.SourceBound.Gauge
public import SigmaModel.Proofs.Stiff.Interpolation.Forms

/-!
# GradSourceBound, source entries
P2:L3148–3156. Read each coordinate component of the gradient using a unit
basis vector. Expand the varying coordinate direction in the same basis.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad GradCompactLift ConditionalInterpolation Finset

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}

@[expose] def fineJet (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (x : g.X) (u : Amb d) (z : EuclidCoords g.X d) : ℝ :=
  conditionalJet (conditionalRemainder D V E) V z ![Sum.inl x] ![(u,0)]

@[expose] def mixedJet (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (x : g.X) (Y : g.Y) (u : Amb d) (v : Amb (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  conditionalJet (conditionalRemainder D V E) V z ![Sum.inl x,Sum.inr Y] ![(u,0),(0,v)]

@[expose] def fineHessian (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (x y : g.X) (u v : Amb d) (z : EuclidCoords g.X d) : ℝ :=
  conditionalJet (conditionalRemainder D V E) V z ![Sum.inl x,Sum.inl y] ![(u,0),(v,0)]

private def coordRotation (Ω : g.X → Amb d →L[ℝ] Amb d) :
    EuclidCoords g.X d →L[ℝ] EuclidCoords g.X d :=
  ContinuousLinearMap.pi fun c =>
    (EuclideanSpace.proj (𝕜 := ℝ) c.2).comp ((Ω c.1).comp (siteL c.1))

private theorem coordRotation_ins (Ω : g.X → Amb d →L[ℝ] Amb d) (x : g.X) (u : Amb d) :
    coordRotation Ω (ins x u) = ins x (Ω x u) := by
  funext c
  change Ω c.1 (siteL c.1 (ins x u)) c.2 = _
  rw [siteL_ins, ins_apply]
  split_ifs with hx
  · rw [hx]
  · simp

private theorem coordRotation_sum (Ω : g.X → Amb d →L[ℝ] Amb d)
    (z : EuclidCoords g.X d) : coordRotation Ω z =
      ∑ y, ∑ j : Fin d, (Ω y (euclidSite z y) j) • ins y (EuclideanSpace.single j 1) := by
  have h (y : g.X) : euclidSite (coordRotation Ω z) y = Ω y (euclidSite z y) := by
    ext j
    rfl
  rw [← sum_ins (coordRotation Ω z)]
  apply sum_congr rfl
  intro y _
  rw [h, ins_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ins_single]

theorem source_entries (h : Base D V E) (b : Param g d)
    (x : g.X) (u : g.Y → Amb (d+1)) (Ω : g.X → Amb d →L[ℝ] Amb d)
    (hdecomp : ∀ z, h.dotRem b z = fderiv ℝ (shortRem D V E)
      (h.baseParam.1,z) (u, fun c => Ω c.1 (euclidSite z c.1) c.2))
    (z : EuclidCoords g.X d) (i : Fin d) :
    let e := EuclideanSpace.single i (1 : ℝ)
    Bg.coordDeriv (x,i) (h.dotRem b) z =
      (∑ Y, mixedJet D V E x Y e (u Y) z) +
      (∑ y, ∑ j : Fin d, Ω y (euclidSite z y) j *
        fineHessian D V E x y e (EuclideanSpace.single j 1) z) +
      fineJet D V E x (Ω x e) z := by
  intro e
  let S := shortRem D V E
  let v := h.baseParam.1
  let L := coordRotation Ω
  have hh : h.dotRem b = fun z => fderiv ℝ S (v,z) (u,L z) := funext hdecomp
  have hS : ContDiffAt ℝ 2 S (v,z) := (shortRem_smoothAt h z).of_le (by simp)
  unfold Bg.coordDeriv
  rw [hh, ← show ins x e = Pi.single (x,i) 1 from ins_single x i,
    mixed_deriv_linear_slice hS, coordRotation_ins]
  have he : (u,L z) =
      (∑ Y, (Pi.single Y (u Y), (0 : EuclidCoords g.X d))) +
        ∑ y, ∑ j : Fin d, Ω y (euclidSite z y) j •
          ((0 : g.Y → Amb (d+1)), ins y (EuclideanSpace.single j 1)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_zero, sum_const_zero, add_zero]
      exact (coarse_sum u).symm
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_mk, sum_const_zero, zero_add]
      exact coordRotation_sum Ω z
  change fderiv ℝ (fderiv ℝ S) (v,z) (0,ins x e) (u,L z) +
    fderiv ℝ S (v,z) (0,ins x (Ω x e)) = _
  rw [he, map_add, map_sum, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  have hr : S = jetAmbient (conditionalRemainder D V E) := rfl
  rw [hr]
  change _ = _
  simp only [v, Base.baseParam, fineJet, mixedJet, fineHessian, jet_z, jet_zz, jet_zV]

end

end SigmaModel.GradSourceBound

module

public import SigmaModel.Proofs.Exp.TorusWeights.Energy
public import SigmaModel.Proofs.Exp.TorusWeights.Masks

/-! Readout of the affine physical field on the common lift (paper L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))
local notation "V₀" V => (fun o => V (X.T'.proj o))

/-- Scale and kernel data required for the comparison of physical integrands. -/
structure IntegrationData (X : StepOn 𝕜 n G G') : Prop extends KernelData X where
  M_pos : 1 ≤ X.M
  radius : 0 < X.S.rStar
  threshold : 0 < X.u
  mask_radius : X.S.rStar * Real.log (2 / X.u) ≤ X.M

include h

theorem RegionLift.output_mask_eq (V : Config G' n) (e : EdgeOf Lattice) :
    X.T'.mask X.S.rStar X.u' V (X.T'.projEdge e) =
      Y.T'.mask Y.S.rStar Y.u' (V₀ V) e := by
  rw [h.folded.plane.2, show Y.S = X.S from congrArg StepData.S h.folded.data,
    show Y.u' = X.u' from congrArg StepData.u' h.folded.data]
  exact mask_project X.T' V e X.S.rStar X.u'

/-- The entire quadratic energy data agrees for the matched configurations. -/
theorem RegionLift.quad_eq (hd : IntegrationData X) (V : Config G' n)
    (q : Config Lattice n) (q' : Config G n)
    (hq : SampleAgreement (X := X) (Y := Y) (C := C) V q q') :
    reindexEnergy (X.quad P' q' V) h.edgesEquiv h.coarseEdgesEquiv
      h.blocksEquiv h.normalEquiv = Y.quad P q (V₀ V) := by
  unfold StepOn.quad
  exact h.energy_eq hd.toKernelData false V q q' hq.toSpinAgreement _ _
    (fun o ho => h.chosen_eq hq.toSpinAgreement ho rfl (by simp))
    (fun _ he => h.mask_eq hq hd.M_pos hd.radius hd.threshold hd.mask_radius he)
    (fun e _ => h.output_mask_eq V e)

theorem RegionLift.parent_agreement (V : Config G' n) :
    SampleAgreement (X := X) (Y := Y) (C := C) V (Y.parent (V₀ V)) (X.parent V) :=
  ⟨⟨fun x _ => h.parent_eq V x⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The physical bond row is identical on a corresponding sample. -/
theorem RegionLift.phys_fine_eq (hd : IntegrationData X) (V : Config G' n)
    (q : Config Lattice n) (q' : Config G n)
    (hq : SampleAgreement (X := X) (Y := Y) (C := C) V q q')
    (i : Fin 2) {e : EdgeOf Lattice} (he : e ∈ Y.edges P) :
    X.phys P' q' V (.inl (i, X.T.projEdge e)) = Y.phys P q (V₀ V) (.inl (i, e)) := by
  have he' : X.T.projEdge e ∈ X.edges P' :=
    h.edges_image ▸ Finset.mem_image_of_mem _ he
  simp only [StepOn.phys, dite_eq_left he, dite_eq_left he']
  have hE := h.quad_eq hd V q q' hq
  let r : Fin 2 × ↥(Y.edges P) := (i, ⟨e, he⟩)
  have hX := energyX_reindex (X.quad P' q' V) h.edgesEquiv h.coarseEdgesEquiv
    h.blocksEquiv h.normalEquiv r
  have hZ := energyzw_reindex (X.quad P' q' V) h.edgesEquiv h.coarseEdgesEquiv
    h.blocksEquiv h.normalEquiv (.inl r)
  rw [hE] at hX hZ
  exact congrArg₂ (· - ·) hX.symm hZ.symm

/-- The physical block row is identical on a corresponding sample. -/
theorem RegionLift.phys_block_eq (hd : IntegrationData X) (V : Config G' n)
    (q : Config Lattice n) (q' : Config G n)
    (hq : SampleAgreement (X := X) (Y := Y) (C := C) V q q')
    {o : Lattice} (ho : o ∈ P) :
    X.phys P' q' V (.inr (X.T'.proj o)) = Y.phys P q (V₀ V) (.inr o) := by
  have ho' : X.T'.proj o ∈ P' := h.region_image.symm ▸ Finset.mem_image_of_mem _ ho
  simp only [StepOn.phys, dite_eq_left ho, dite_eq_left ho']
  have hE := h.quad_eq hd V q q' hq
  have hZ := energyzw_reindex (X.quad P' q' V) h.edgesEquiv h.coarseEdgesEquiv
    h.blocksEquiv h.normalEquiv (.inr ⟨o, ho⟩)
  rw [hE] at hZ
  have hObs := congrArg (fun D => D.obs ⟨o, ho⟩) hE
  change (X.quad P' q' V).obs ⟨X.T'.proj o, ho'⟩ =
      (Y.quad P q (V₀ V)).obs ⟨o, ho⟩ at hObs
  exact congrArg₂ (· - ·) hObs hZ.symm

end SigmaModel.TorusWeightsProof

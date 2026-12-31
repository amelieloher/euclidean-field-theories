module

public import SigmaModel.Proofs.Exp.TorusWeights.Tail

/-! Output kinetic tail and the finite sums over kinetic tails (L1463–L1467, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include h

theorem MatchedState.tailOutSummand_eq {B : Finset Lattice} (hB : B ⊆ P)
    {e : EdgeOf Lattice} (he : e ∈ Y.T'.bondsIn P) (r : EdgeOf Lattice × EdgeOf Lattice) :
    let a := X.T'.lift (X.T'.proj e.1) - e.1
    X.tailOutSummand s' (B.image X.T'.proj) (X.T'.projEdge e)
      (edgeShift a r.1, edgeShift a r.2) = Y.tailOutSummand s B e r := by
  dsimp only
  let a := X.T'.lift (X.T'.proj e.1) - e.1
  change X.tailOutSummand s' (B.image X.T'.proj) (X.T'.projEdge e)
    (edgeShift a r.1, edgeShift a r.2) = Y.tailOutSummand s B e r
  have ⟨ha, heq⟩ := lift_edge_shift X.T' e
  change X.T'.proj a = 0 at ha
  change _ = edgeShift a e at heq
  have hYlift (x : Lattice) : Y.T'.lift x = x := by rw [h.region.folded.plane.2]; rfl
  have hYproj : (Y.T'.proj : Lattice → Lattice) = id := by
    rw [h.region.folded.plane.2]
    rfl
  have hYedge (u : EdgeOf Lattice) : Y.T'.projEdge u = u := by
    rw [h.region.folded.plane.2]
    rfl
  have hkey := h.region.coarse_key_iff hB (path_pair_connected e r.1 r.2)
    (coarse_place_mem he) (path_pair_anchor e r.1 r.2)
  have hM := congrArg StepData.M h.region.folded.data
  have hO := congrArg StepData.O h.region.folded.data
  obtain ⟨ε, hε⟩ := h.integration.root'
  have hdif (u : EdgeOf Lattice) :
      X.T'.diff V (X.T'.projEdge u) = Y.T'.diff (V₀ V) u := by
    rw [h.region.folded.plane.2]
    unfold Periods.diff
    simp [Periods.tip, Periods.step, Periods.plane, Periods.projEdge]
  have hId (S : Finset Lattice) :
      @Finset.image Lattice Lattice (Classical.decEq Lattice) id S = S := by
    ext z
    simp
  unfold StepOn.tailOutSummand
  dsimp only
  rw [heq, hYlift, hYproj, hId, hM, hO, hε, h.region.geometry.grid_eq]
  simp only [path_pair_image_shift X.T' ha, shifted_coarseDist, shifted_edgeKer,
    edge_proj_shift X.T' ha, hYedge, hkey, hdif, Prod.eta]

theorem MatchedState.tailIn_eq {o : Lattice} (ho : o ∈ P) {B : Finset Lattice} (hB : B ⊆ P) :
    X.tailIn s' (X.T'.proj o) (B.image X.T'.proj) = Y.tailIn s o B := by
  unfold StepOn.tailIn
  dsimp only
  rw [← Finset.sum_attach (X.edges P'), ← Finset.sum_attach (Y.edges P)]
  symm
  apply Fintype.sum_equiv h.region.edgesEquiv
  intro e
  have ht : (∑' r, X.tailInSummand s' (B.image X.T'.proj) (X.T.projEdge e.val) r) =
      ∑' r, Y.tailInSummand s B e.val r := by
    let a := X.T.lift (X.T.proj e.val.1) - e.val.1
    rw [← (Equiv.prodCongr (edgeEquiv a) (edgeEquiv a)).tsum_eq]
    exact tsum_congr fun r => h.tailInSummand_eq hB e.property r
  change _ = endWeight X.g X.T X.T' (X.T.projEdge e.val) (X.T'.proj o) *
    (X.T.mask X.S.rStar X.u q' (X.T.projEdge e.val) / 2) *
      (∑' r, X.tailInSummand s' (B.image X.T'.proj) (X.T.projEdge e.val) r)
  rw [ht, h.endWeight_eq e.property ho, h.region.mask_eq h.spin h.integration.M_pos
    h.integration.radius h.integration.threshold h.integration.mask_radius e.property]

theorem MatchedState.tailOut_eq {o : Lattice} (ho : o ∈ P) {B : Finset Lattice}
    (hB : B ⊆ P) :
    X.tailOut s' (X.T'.proj o) (B.image X.T'.proj) = Y.tailOut s o B := by
  unfold StepOn.tailOut
  dsimp only
  rw [← Finset.sum_attach (X.T'.bondsIn P'), ← Finset.sum_attach (Y.T'.bondsIn P)]
  symm
  apply Fintype.sum_equiv h.region.coarseEdgesEquiv
  intro e
  have ht : (∑' r, X.tailOutSummand s' (B.image X.T'.proj) (X.T'.projEdge e.val) r) =
      ∑' r, Y.tailOutSummand s B e.val r := by
    let a := X.T'.lift (X.T'.proj e.val.1) - e.val.1
    rw [← (Equiv.prodCongr (edgeEquiv a) (edgeEquiv a)).tsum_eq]
    exact tsum_congr fun r => h.tailOutSummand_eq hB e.property r
  change _ = coarseEndWeight X.T' (X.T'.projEdge e.val) (X.T'.proj o) *
    ((if hasOutput m' then X.T'.mask X.S.rStar X.u' V (X.T'.projEdge e.val) else 1) / 2) *
      (∑' r, X.tailOutSummand s' (B.image X.T'.proj) (X.T'.projEdge e.val) r)
  rw [ht, h.coarseEndWeight_eq e.property ho, h.region.output_mask_eq V e.val]
  simp only [hasOutput_eq (X := X) (C := C)]

end SigmaModel.TorusWeightsProof

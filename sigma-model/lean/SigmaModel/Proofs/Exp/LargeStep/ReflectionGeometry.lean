module

public import SigmaModel.Proofs.Exp.LargeStep.HalfTurn
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Geometry of the reflected regular step (Margins, L1350, L1405)
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.Margins

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Keep the projection, and use reflected representatives. -/
def reflectPeriods (T : Periods G) (c : Lattice) : Periods G where
  proj := T.proj
  lift x := c - T.lift (halfSite (T.proj c) x)
  proj_lift x := by
    rw [map_sub, T.proj_lift]
    exact sub_sub_cancel (T.proj c) x

theorem reflect_lift (T : Periods G) (c : Lattice) (x : G) :
    (reflectPeriods T c).lift (halfSite (T.proj c) x) = c - T.lift x := by
  change c - T.lift (halfSite (T.proj c) (halfSite (T.proj c) x)) = _
  rw [show halfSite (T.proj c) (halfSite (T.proj c) x) = x from
    (halfSite (T.proj c)).left_inv x]

theorem reflect_coarse_lift (T : Periods G') (Y : G') :
    (reflectPeriods T 0).lift (-Y) = -T.lift Y := by
  change (0 : Lattice) - T.lift (T.proj 0 - -Y) = _
  simp

noncomputable def reflected {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G') :
    StepOn 𝕜 n G G' :=
  { X with T := reflectPeriods X.T X.g.twiceCentre, T' := reflectPeriods X.T' 0 }

def siteTurn {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G') : G ≃ G :=
  halfSite (X.T.proj X.g.twiceCentre)

def edgeTurn {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G') : EdgeOf G ≃ EdgeOf G :=
  halfEdge (X.T.proj X.g.twiceCentre) X.T.step

def coarseEdgeTurn (T : Periods G') : EdgeOf G' ≃ EdgeOf G' :=
  halfEdge 0 T.step

def markTurn {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G') :
    Mark G G' ≃ Mark G G' :=
  Equiv.sumCongr (edgeTurn X) (Equiv.sumCongr (Equiv.neg G') (coarseEdgeTurn X.T'))

def rowTurn {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G') :
    RowOf G ⊕ G' ≃ RowOf G ⊕ G' :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (edgeTurn X)) (Equiv.neg G')

def turnState {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')
    (s : StepState n G G') : StepState n G G' :=
  ⟨s.B.map (Equiv.neg G').toEmbedding, s.m.map (markTurn X).toEmbedding,
    fun Y => s.V (-Y), fun x => s.q ((siteTurn X).symm x)⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

theorem reflect_regular {r : ℕ} {K δ κ : ℝ} {disk : Bool}
    (h : X.IsRegular r K δ κ disk) : (reflected X).IsRegular r K δ κ disk := by
  refine ⟨h.coarse, h.long, h.order, ?_, ?_, h.small, h.small'⟩
  · exact ⟨h.smooth.scale_pos, h.smooth.supp, h.smooth.isLocal, h.smooth.invariant,
      h.smooth.smooth, h.smooth.bound⟩
  · exact ⟨h.cover.scale_pos, h.cover.measurable, h.cover.isLocal, h.cover.active,
      h.cover.invariant, h.cover.bound⟩

theorem reflect_blockOf (hg : X.g.IsLawful) (x : G) :
    (reflected X).T.blockOf X.g (reflected X).T' (siteTurn X x) =
      -X.T.blockOf X.g X.T' x := by
  change X.T'.proj (X.g.index ((reflectPeriods X.T X.g.twiceCentre).lift
    (siteTurn X x))) = _
  rw [siteTurn, reflect_lift]
  change X.T'.proj (X.g.index (halfSite X.g.twiceCentre (X.T.lift x))) = _
  rw [half_index hg, map_neg]
  rfl

theorem reflect_parent (hg : X.g.IsLawful) (s : StepState n G G') (x : G) :
    (reflected X).parent (turnState X s).V (siteTurn X x) = X.parent s.V x := by
  change (turnState X s).V ((reflected X).T.blockOf X.g (reflected X).T'
    (siteTurn X x)) = _
  rw [reflect_blockOf X hg]
  simp [turnState, StepOn.parent]

theorem reflect_siteOf (Y : G') (k : Lattice) :
    (reflected X).T.siteOf X.g (reflected X).T' (-Y) (halfSite X.g.twiceCentre k) =
      siteTurn X (X.T.siteOf X.g X.T' Y k) := by
  change X.T.proj (X.g.mat *ᵥ (reflectPeriods X.T' 0).lift (-Y) +
    (X.g.twiceCentre - k)) = X.T.proj X.g.twiceCentre -
      X.T.proj (X.g.mat *ᵥ X.T'.lift Y + k)
  rw [reflect_coarse_lift, Matrix.mulVec_neg, ← map_sub]
  congr 1
  abel

theorem half_block (hg : X.g.IsLawful) (k : Lattice) :
    halfSite X.g.twiceCentre k ∈ X.g.block ↔ k ∈ X.g.block := by
  rw [ObsFold.mem_block hg, ObsFold.mem_block hg, half_index hg, neg_eq_zero]

theorem reflect_tip (e : EdgeOf G) :
    (reflected X).T.tip (edgeTurn X e) = siteTurn X e.1 := by
  change X.T.proj X.g.twiceCentre - e.1 - X.T.step e.2 + X.T.step e.2 = _
  rw [sub_add_cancel]
  rfl

theorem reflect_base (e : EdgeOf G) :
    (edgeTurn X e).1 = siteTurn X (X.T.tip e) := by
  change X.T.proj X.g.twiceCentre - e.1 - X.T.step e.2 =
    X.T.proj X.g.twiceCentre - (e.1 + X.T.step e.2)
  rw [sub_sub]

theorem coarse_reflect_tip (e : EdgeOf G') :
    (reflected X).T'.tip (coarseEdgeTurn X.T' e) = -e.1 := by
  change 0 - e.1 - X.T'.step e.2 + X.T'.step e.2 = _
  rw [sub_add_cancel, zero_sub]

theorem coarse_reflect_base (e : EdgeOf G') :
    (coarseEdgeTurn X.T' e).1 = -X.T'.tip e := by
  change 0 - e.1 - X.T'.step e.2 = -(e.1 + X.T'.step e.2)
  rw [sub_sub, zero_sub]

theorem reflect_diff (q : Config G n) (e : EdgeOf G) :
    (reflected X).T.diff (fun x => q ((siteTurn X).symm x)) (edgeTurn X e) =
      -X.T.diff q e := by
  simp only [Periods.diff, reflect_tip, reflect_base, Equiv.symm_apply_apply, neg_sub]

theorem coarse_reflect_diff (V : Config G' n) (e : EdgeOf G') :
    (reflected X).T'.diff (fun Y => V (-Y)) (coarseEdgeTurn X.T' e) =
      -X.T'.diff V e := by
  simp only [Periods.diff, coarse_reflect_tip X, coarse_reflect_base, neg_neg, neg_sub]

end SigmaModel.Margins

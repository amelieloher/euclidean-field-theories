module

public import SigmaModel.Proofs.Exp.TorusWeights.Region

/-! Spin and block readouts on the common lift (paper L1501–L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))
local notation "V₀" V => (fun o => V (X.T'.proj o))

include h

/-- Parent readout commutes with the two quotient maps, even outside the region. -/
theorem RegionLift.parent_eq (V : Config G' n) (x : Lattice) :
    X.parent V (X.T.proj x) = Y.parent (V₀ V) x := by
  unfold StepOn.parent
  rw [Tools.blockOf_proj h.patch.grid h.patch.coarse, h.folded.plane.1,
    h.folded.plane.2, h.geometry.grid_eq]
  rfl

/-- The site at a fixed offset of a projected block is the projection of the plane site. -/
theorem RegionLift.siteOf_eq (o k : Lattice) :
    X.T.siteOf X.g X.T' (X.T'.proj o) k =
      X.T.proj (Y.T.siteOf Y.g Y.T' o k) := by
  have hp : X.T.proj (X.g.mat *ᵥ (X.T'.lift (X.T'.proj o) - o)) = 0 :=
    (h.patch.coarse _).mpr ⟨_, by simp [X.T'.proj_lift], rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
  rw [h.folded.plane.1, h.folded.plane.2, h.geometry.grid_eq]
  simp [Periods.siteOf, Periods.plane, hp]

/-- Offsets of all blocks in the support read fine sites of that support. -/
theorem RegionLift.offset_mem {o k : Lattice} (ho : o ∈ P) (hk : k ∈ X.g.block) :
    Y.T.siteOf Y.g Y.T' o k ∈ Y.sites P := by
  change Y.T.siteOf Y.g Y.T' o k ∈ sitesOf Y.g Y.T Y.T' P
  simp only [sitesOf, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨o, ho, k, ?_, rfl⟩
  rwa [h.geometry.grid_eq]

/-- Input configurations agree at corresponding fine sites in the common region. -/
structure SpinAgreement (q : Config Lattice n) (q' : Config G n) : Prop where
  sites : ∀ x ∈ Y.sites P, q' (X.T.proj x) = q x

variable {q : Config Lattice n} {q' : Config G n} (hq : SpinAgreement
    (X := X) (Y := Y) (C := C) q q')

include hq

theorem RegionLift.diff_eq {e : EdgeOf Lattice} (he : e ∈ Y.edges P) :
    X.T.diff q' (X.T.projEdge e) = Y.T.diff q e := by
  have he' := he
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at he'
  unfold Periods.diff
  have ht : X.T.tip (X.T.projEdge e) = X.T.proj (Y.T.tip e) := by
    rw [h.folded.plane.1]
    simp [Periods.tip, Periods.step, Periods.projEdge, Periods.plane]
  rw [ht, hq.sites _ he'.2, show (X.T.projEdge e).1 = X.T.proj e.1 from rfl,
    hq.sites e.1 he'.1]

theorem RegionLift.coord_eq (V : Config G' n) {x : Lattice} (hx : x ∈ Y.sites P) :
    X.coord V q' (X.T.proj x) = Y.coord (V₀ V) q x := by
  unfold StepOn.coord
  rw [h.parent_eq V x, hq.sites x hx]

theorem RegionLift.turnSq_eq (V : Config G' n) {x : Lattice} (hx : x ∈ Y.sites P) :
    X.turnSq V q' (X.T.proj x) = Y.turnSq (V₀ V) q x := by
  unfold StepOn.turnSq
  rw [h.parent_eq V x, hq.sites x hx]

/-- Block means agree under reading the matched fine sites. -/
theorem RegionLift.mean_eq {o : Lattice} (ho : o ∈ P) :
    X.g.mean (fun k => (q' (X.T.siteOf X.g X.T' (X.T'.proj o) k) : Amb n)) =
      Y.g.mean (fun k => (q (Y.T.siteOf Y.g Y.T' o k) : Amb n)) := by
  have he := h.geometry.grid_eq
  unfold StepGrid.mean
  rw [show Y.g.block = X.g.block from congrArg StepGrid.block he]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  rw [h.siteOf_eq o k, hq.sites _ (h.offset_mem ho hk), he]

/-- Direction choices transport when the offsets of an actual draw agree. -/
theorem RegionLift.chosen_eq {A : G' → Option Lattice} {A₀ : Lattice → Option Lattice}
    {o : Lattice} (ho : o ∈ P) (hA : A (X.T'.proj o) = A₀ o)
    (hmem : ∀ k, A₀ o = some k → k ∈ X.g.block) :
    X.chosen A q' (X.T'.proj o) = Y.chosen A₀ q o := by
  unfold StepOn.chosen
  rw [hA]
  cases he : A₀ o with
  | none =>
    simp only
    rw [h.mean_eq hq ho]
  | some k =>
    simp only
    rw [h.siteOf_eq o k, hq.sites _ (h.offset_mem ho (hmem k he))]

end SigmaModel.TorusWeightsProof

module

public import SigmaModel.Proofs.Exp.TorusWeights.Affine
public import SigmaModel.Proofs.Exp.Translation.MatrixReindex

/-! Reindexing the restricted matrix walks (paper L1460–L1463, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

noncomputable local instance decEqWalkRegion {H : Type} (P : Finset H) : DecidableEq P :=
  @Subtype.instDecidableEq H (fun x => x ∈ P) (Classical.decEq H)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))

include h

theorem RegionLift.sub_sites_image (R : Finset Lattice) (hR : R ⊆ P) :
    (Y.sites R).image X.T.proj = X.sites (R.image X.T'.proj) := by
  have hp : CommonPatch X.g X.T X.T' R w :=
    ⟨h.patch.grid, h.patch.coarse, by
      obtain ⟨c, hc⟩ := h.patch.small
      exact ⟨c, fun z hz => hc z (hR hz)⟩, h.patch.long, h.patch.positive⟩
  change (sitesOf Y.g Y.T Y.T' R).image X.T.proj = _
  rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2]
  exact hp.sites_image

omit [AddCommGroup G] [AddCommGroup G'] h in
theorem sites_mono {H H' : Type} [AddCommGroup H] [AddCommGroup H']
    (Z : StepOn 𝕜 n H H') {S T : Finset H'} (hs : S ⊆ T) :
    Z.sites S ⊆ Z.sites T := by
  intro x hx
  simp only [StepOn.sites, sitesOf, Finset.mem_biUnion] at hx ⊢
  obtain ⟨o, ho, hx⟩ := hx
  exact ⟨o, hs ho, hx⟩

variable (V : Config G' n) (q : Config Lattice n) (q' : Config G n)

local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

theorem RegionLift.freeIn_image (R : Finset Lattice) (hR : R ⊆ P) :
    (Y.freeIn s R).image X.T.proj = X.freeIn s' (R.image X.T'.proj) := by
  unfold StepOn.freeIn
  dsimp only
  rw [← h.free_image, ← h.sub_sites_image R hR]
  ext x
  simp only [Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
    have ha' := ha
    simp only [StepOn.free, Finset.mem_filter] at ha'
    have hEq := h.fine_inj ha'.1 (sites_mono Y hR hb) (hax.trans hbx.symm)
    exact ⟨a, ⟨ha, hEq.symm ▸ hb⟩, hax⟩

/-- The free coordinates within any subset of the common region have the induced bijection. -/
@[expose] noncomputable def RegionLift.walkEquiv (R : Finset Lattice) (hR : R ⊆ P) :
    Y.freeIn s R ≃ X.freeIn s' (R.image X.T'.proj) :=
  finsetImageEquiv _ _ X.T.proj (h.freeIn_image V q q' R hR) fun x hx y hy he => by
    simp only [StepOn.freeIn, Finset.mem_coe, Finset.mem_inter] at hx hy
    exact h.fine_inj (sites_mono Y hR hx.2) (sites_mono Y hR hy.2) he

omit h in
/-- An index of a restricted walk has its parent index in the full free set. -/
theorem walk_mem_free (R : Finset Lattice) (x : Y.freeIn s R) : x.val ∈ Y.free P m := by
  have hx := x.property
  simp only [StepOn.freeIn, Finset.mem_inter] at hx
  exact hx.1

theorem RegionLift.walkA_eq (R : Finset Lattice) (hR : R ⊆ P) (hp : PrecisionData X) :
    pullMatrix (h.walkEquiv V q q' R hR) (X.walkA s' (R.image X.T'.proj)) = Y.walkA s R := by
  ext x y
  change X.prec (X.T.proj x) (X.T.proj y) = Y.prec x y
  have hx := walk_mem_free V q R x
  have hy := walk_mem_free V q R y
  simp only [StepOn.free, Finset.mem_filter] at hx hy
  exact h.precision_eq hp hx.1 hy.1

theorem RegionLift.walkC_eq (R : Finset Lattice) (hR : R ⊆ P) (hp : PrecisionData X) :
    pullMatrix (h.walkEquiv V q q' R hR) (X.walkC s' (R.image X.T'.proj)) = Y.walkC s R := by
  ext x y
  have he := h.cov_eq hp ⟨x, walk_mem_free V q R x⟩ ⟨y, walk_mem_free V q R y⟩
  exact he

theorem RegionLift.walkT_eq (R : Finset Lattice) (hR : R ⊆ P) :
    X.walkT s' (R.image X.T'.proj) ∘ h.walkEquiv V q q' R hR = Y.walkT s R := by
  funext x
  exact h.parent_eq V x


theorem RegionLift.walkH_eq (R : Finset Lattice) (hR : R ⊆ P) (hp : PrecisionData X) :
    pullMatrix (h.walkEquiv V q q' R hR) (X.walkH s' (R.image X.T'.proj)) =
      Y.walkH s R := by
  classical
  let e := h.walkEquiv V q q' R hR
  let U' : Matrix (X.freeIn s' (R.image X.T'.proj)) (X.freeIn s' (R.image X.T'.proj)) ℝ :=
    Matrix.of fun x y => @windowDefect G (Classical.decEq G)
      X.prec X.T.dist (X.free P' m') X.range 0 x y
  let U : Matrix (Y.freeIn s R) (Y.freeIn s R) ℝ :=
    Matrix.of fun x y => @windowDefect Lattice (Classical.decEq Lattice)
      Y.prec Y.T.dist (Y.free P m) Y.range 0 x y
  have hU : pullMatrix e U' = U := by
    ext x y
    have he := h.defect_eq hp 0 ⟨x, walk_mem_free V q R x⟩ ⟨y, walk_mem_free V q R y⟩
    change @windowDefect G (Classical.decEq G) X.prec X.T.dist (X.free P' m')
      X.range 0 (X.T.proj x) (X.T.proj y) =
      @windowDefect Lattice (Classical.decEq Lattice) Y.prec Y.T.dist (Y.free P m)
        Y.range 0 x y
    convert he <;> rfl
  have hi : pullMatrix e (1 + U')⁻¹ = (1 + U)⁻¹ := by
    rw [pullMatrix_inv, map_add, map_one, hU]
  change pullMatrix e ((1 + U')⁻¹ * X.walkA s' (R.image X.T'.proj)) = (1 + U)⁻¹ * Y.walkA s R
  rw [map_mul, hi, h.walkA_eq V q q' R hR hp]

end SigmaModel.TorusWeightsProof



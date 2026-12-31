module

public import SigmaModel.Proofs.Exp.TorusWeights.IncomingSmooth
public import SigmaModel.Proofs.Exp.TorusWeights.PolyValue
public import SigmaModel.Proofs.Exp.Translation.NonlocalTerms

/-! Polynomial exponent on the common lift (paper L1467, L1642–L1646, L2112). -/

public section

open scoped Classical Matrix

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation LocSiteSums ExpPolynomialTerms

noncomputable local instance decEqPolynomial : DecidableEq Lattice :=
  fun a b => Classical.propDecidable (a = b)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image (projLabel X.T X.T'))
local notation "V₀" V => (fun o => V (X.T'.proj o))

theorem plane_add (x y : Lattice) : toPlane (x + y) = toPlane x + toPlane y := by
  apply Prod.ext <;> rfl

include h

theorem RegionLift.polyEdges_eq {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice) :
    X.polyEdges r (X.T.proj x) = (Y.polyEdges r x).image X.T.projEdge := by
  let a := X.T.lift (X.T.proj x) - x
  have ha : X.T.proj a = 0 := by simp [a, X.T.proj_lift]
  have hL : X.T.lift (X.T.proj x) = x + a := by dsimp [a]; abel
  have hY : Y.T.lift x = x := by rw [h.folded.plane.1]; rfl
  have hp : ∀ z : Lattice, Y.T.proj z = z := by
    intro z
    rw [h.folded.plane.1]
    rfl
  unfold StepOn.polyEdges
  rw [hL, hY, plane_add, polyGraphOn_shift,
    show Y.sym = X.sym from congrArg StepData.sym h.folded.data]
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro e _
  simp [toLattice_add, toLattice_toPlane, hp, Periods.projEdge, ha]

variable (V : Config G' n) (q : Config Lattice n) (q' : Config G n)
    (hq : SpinAgreement (X := X) (Y := Y) (C := C) q q')

local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include hq

theorem RegionLift.polyValue_eq {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) {x : Lattice}
    (hx : x ∈ Y.sites P) (hQ : Y.T.sites (Y.polyEdges r x) ⊆ Y.sites P) :
    polyTermOn X.sym r (toPlane (X.T.lift (X.T.proj x))) (X.T.extend q') =
      polyTermOn Y.sym r (toPlane (Y.T.lift x)) (Y.T.extend q) := by
  let a := X.T.lift (X.T.proj x) - x
  have ha : X.T.proj a = 0 := by simp [a, X.T.proj_lift]
  have hL : X.T.lift (X.T.proj x) = x + a := by dsimp [a]; abel
  have hY : Y.T.lift x = x := by rw [h.folded.plane.1]; rfl
  have hp : ∀ z : Site 0 0, X.T.extend q' z = X.T.extend q' (z - toPlane a) := by
    intro z
    unfold Periods.extend
    have he := congrArg X.T.proj (toLattice_add (z - toPlane a) (toPlane a))
    rw [sub_add_cancel, toLattice_toPlane, map_add, ha, add_zero] at he
    exact congrArg q' he
  have hshift : X.T.extend q' = fun z => X.T.extend q' (z - toPlane a) := funext hp
  rw [hL, plane_add, hshift, polyTermOn_shift, hY,
    show X.sym = Y.sym from congrArg StepData.sym h.folded.data.symm]
  apply polyTermOn_eq_of_graph
  · unfold Periods.extend
    rw [toLattice_toPlane]
    have he : Y.T.proj x = x := by rw [h.folded.plane.1]; rfl
    rw [he]
    exact hq.sites x hx
  · intro z hz
    have he : Y.T.proj (toLattice z) = toLattice z := by
      rw [h.folded.plane.1]
      rfl
    have hm : Y.T.proj (toLattice z) ∈ Y.T.sites (Y.polyEdges r x) := by
      rw [poly_sites_eq Y, hY]
      exact Finset.mem_image_of_mem _ hz
    unfold Periods.extend
    rw [he]
    exact hq.sites _ (hQ (he ▸ hm))

omit hq in
theorem RegionLift.poly_sites_sub {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (x : Lattice) {B : Finset Lattice} (hB : B ⊆ P)
    (hk : blocksOf Y.g Y.T Y.T' (Y.T.sites (Y.polyEdges r x)) = B) :
    Y.T.sites (Y.polyEdges r x) ⊆ Y.sites P := by
  intro z hz
  apply (h.mem_sites_iff z).mpr
  apply hB
  rw [← hk]
  exact Finset.mem_image_of_mem _ hz

theorem RegionLift.polySummand_eq {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (j : ℕ) {x : Lattice} (hx : x ∈ Y.sites P) {B : Finset Lattice} (hB : B ⊆ P) :
    (if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r (X.T.proj x))) =
        B.image X.T'.proj then
      X.poly j k r * X.graphMask s' (X.polyEdges r (X.T.proj x)) *
        polyTermOn X.sym r (toPlane (X.T.lift (X.T.proj x))) (X.T.extend q') else 0) =
    (if blocksOf Y.g Y.T Y.T' (Y.T.sites (Y.polyEdges r x)) = B then
      Y.poly j k r * Y.graphMask s (Y.polyEdges r x) *
        polyTermOn Y.sym r (toPlane (Y.T.lift x)) (Y.T.extend q) else 0) := by
  have hc : Periods.plane.Connected (Y.T.sites (Y.polyEdges r x)) := by
    rw [← h.folded.plane.1]
    exact poly_sites_conn Y r x
  have hk := h.fine_key_iff hB hc hx (anchor_mem Y r x)
  rw [h.polyEdges_eq r x, h.graph_sites_image]
  simp only [hk]
  split_ifs with he
  · have hQ := h.poly_sites_sub r x hB he
    have hE : Y.polyEdges r x ⊆ Y.edges P := by
      intro e he
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hQ (Finset.mem_union_left _
        (Finset.mem_image_of_mem Prod.fst he)), Finset.mem_univ _⟩,
        hQ (Finset.mem_union_right _ (Finset.mem_image_of_mem Y.T.tip he))⟩
    rw [h.graphMask_eq V q q' hq _ hE, h.polyValue_eq q q' hq r hx hQ,
      show Y.poly = X.poly from congrArg StepData.poly h.folded.data]
  · rfl

theorem RegionLift.polyExp_eq (j : ℕ) {o : Lattice} (ho : o ∈ P)
    {B : Finset Lattice} (hB : B ⊆ P) :
    X.polyExp s' j (X.T'.proj o) (B.image X.T'.proj) = Y.polyExp s j o B := by
  have hos : ({o} : Finset Lattice) ⊆ P := Finset.singleton_subset_iff.mpr ho
  have hs := h.sub_sites_image {o} hos
  rw [Finset.image_singleton] at hs
  unfold StepOn.polyExp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro k _
  rw [← hs, Finset.sum_image
    (fun _ ha _ hb he => h.fine_inj (sites_mono Y hos ha) (sites_mono Y hos hb) he),
    show Y.b = X.b from congrArg StepData.b h.folded.data]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  apply tsum_congr
  intro r
  exact h.polySummand_eq V q q' hq r k.1 (sites_mono Y hos hx) hB

end SigmaModel.TorusWeightsProof

module

public import SigmaModel.Proofs.Loc.Score.PolySites
public import SigmaModel.Proofs.Exp.PolynomialTerms.Graph
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Statements.Step.Poly

/-! On the plane an admitted polynomial graph has only finitely many possible
displacement tuples. The identity symmetry makes its endpoints part of the graph,
LowWindowRetainedBound, L2012 and L2036. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  (X : StepOn 𝕜 n Lattice Lattice)

/-- Every retained graph vertex belongs to a fine site of one of its visited blocks. -/
theorem polynomial_graph_sites (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : Lattice) (P : Finset Lattice)
    (hP : blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) ⊆ P) :
    X.T.sites (X.polyEdges r x) ⊆ X.sites P := by
  classical
  let _ : DecidableEq Lattice := Classical.decEq _
  intro y hy
  apply (Tools.step_mem_sites_iff X hg hc P y).mpr
  apply hP
  unfold blocksOf
  exact Finset.mem_image_of_mem _ hy

/-- Finiteness of admitted displacement tuples on the plane, regardless of the
decay of their coefficients. -/
theorem plane_poly_support_finite (hT : X.T = Periods.plane)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hsym : (false,false,false) ∈ X.sym) (x : Lattice) (P : Finset Lattice) (h : ℕ) :
    {r : Fin h → Site 0 0 × Site 0 0 |
      blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P}.Finite := by
  classical
  let _ : DecidableEq Lattice := Classical.decEq _
  let S : Finset (Site 0 0) := (X.sites P).image fun y => toPlane y - toPlane x
  have hS : {r : Fin h → Site 0 0 × Site 0 0 | ∀ i, r i ∈ (S ×ˢ S : Finset _)}.Finite :=
    Set.Finite.pi' (fun _ => (S ×ˢ S).finite_toSet)
  apply hS.subset
  intro r hr
  have hsites := polynomial_graph_sites X hg hc r x P (le_of_eq hr)
  have hm (y : Site 0 0) (hy : toPlane x + y ∈
      bondSites (polyGraphOn X.sym r (toPlane x))) : y ∈ S := by
    have hy' : toLattice (toPlane x + y) ∈ X.T.sites (X.polyEdges r x) := by
      rw [ExpPolynomialTerms.poly_sites_eq, hT]
      exact Finset.mem_image.mpr ⟨_,hy,rfl⟩
    have hx : toLattice (toPlane x + y) ∈ X.sites P := hsites hy'
    apply mem_image.mpr
    refine ⟨toLattice (toPlane x + y),hx,?_⟩
    have hinj := toLattice_injective (show toLattice (toPlane (toLattice
      (toPlane x + y))) = toLattice (toPlane x + y) by rw [LocSiteSums.toLattice_toPlane])
    rw [hinj, add_sub_cancel_left]
  intro i
  have hends := LocScore.polyOffsets_mem X.sym r (toPlane x) hsym i
  simp only [sqMap, Bool.false_eq_true, ite_false] at hends
  exact mem_product.mpr ⟨hm _ hends.1, hm _ hends.2⟩

end SigmaModel.WindowRetained

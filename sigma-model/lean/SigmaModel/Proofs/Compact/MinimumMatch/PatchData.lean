module

public import SigmaModel.Proofs.Compact.MinimumMatch.PatchAgreement
public import SigmaModel.Proofs.Compact.MinimumMatch.Radii

/-! Geometry shared by the three matched-patch comparisons, P2:L1055–1074. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

structure MatchedPatch (g g' : Grid) (x : g.X) (x' : g'.X) (l : ℕ) where
  legal : g.Legal
  legal' : g'.Legal
  side : g.L = g'.L
  m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) (2 * l + g.L + 4)
  same : m.sameGrid = true → g.fine = g'.fine
  cross : m.sameGrid = false → g.fine ≤ g'.fine
  regular : m.sameGrid = false → g'.remainder = 0
  size : 2 * (g.L * (2 * l + 1)) < g.fine
  centre : g.MatchedSites g' x x' (2 * l + g.L + 4) m

namespace MatchedPatch

variable {g g' : Grid} {x : g.X} {x' : g'.X} {l : ℕ}

theorem margin (_p : MatchedPatch g g' x x' l) :
    l + g.L ≤ 2 * l + g.L + 4 := by omega

@[expose] noncomputable def equiv (p : MatchedPatch g g' x x' l) :
    FinePatch g (g.index x) l ≃ FinePatch g' (g'.index x') l :=
  finePatchEquiv p.legal p.legal' p.margin p.m p.side p.same p.regular

theorem mem (_p : MatchedPatch g g' x x' l) (y : g.X)
    (hy : siteDist (g.index x) (g.index y) ≤ l) :
    g.index y ∈ neighbourhood ({g.index x} : Finset g.Y) l := by
  rw [mem_single_neighbourhood, Bg.PathGeometry.dist_comm]
  exact hy

@[expose] noncomputable def map (p : MatchedPatch g g' x x' l) (y : g.X) : g'.X :=
  if hy : g.index y ∈ neighbourhood ({g.index x} : Finset g.Y) l then
    (p.equiv ⟨y, hy⟩).val else x'

theorem map_eq (p : MatchedPatch g g' x x' l) (y : FinePatch g (g.index x) l) :
    p.map y.val = (p.equiv y).val := by rw [map, dite_eq_left y.property]

theorem map_centre (p : MatchedPatch g g' x x' l) : p.map x = x' := by
  rw [p.map_eq ⟨x, by simp [neighbourhood, siteDist]⟩]
  exact finePatchEquiv_center p.legal p.legal' p.margin p.m p.side p.same p.regular p.centre

theorem profile_agreement (p : MatchedPatch g g' x x' l) {n : ℕ}
    (V : Config g.Y n) (V' : Config g'.Y n)
    (hV : ∀ Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + g.L + 4),
      siteDist (g.index x) Y ≤ l → V Y = V' (p.m.equiv Y))
    (y : FinePatch g (g.index x) l) :
    V (g.index y.val) = V' (g'.index (p.equiv y).val) := by
  rw [equiv, finePatchEquiv_index]
  exact hV (inclNeighbourhood (by omega : l ≤ 2 * l + g.L + 4)
    ⟨g.index y.val, y.property⟩) (by
      change siteDist (g.index x) (g.index y.val) ≤ l
      rw [Bg.PathGeometry.dist_comm]
      exact (mem_single_neighbourhood _ _ _).1 y.property)

/-- Every fine singleton in a smaller patch has a canonical fine match. -/
@[expose] noncomputable def singleton (p : MatchedPatch g g' x x' l)
    (y : FinePatch g (g.index x) l) (t u : ℕ) (ht : t ≤ l)
    (hy : siteDist (g.index x) (g.index y.val) ≤ t)
    (hu : u + 4 * (g.L + 1) ≤ g.L * (l - t)) :
    Match ({y.val} : Finset g.X) ({(p.equiv y).val} : Finset g'.X) u :=
  liftedSingletonMatch p.legal p.legal' p.margin p.m p.side p.same p.cross p.regular p.size
    y t u ht hy hu

theorem singleton_apply (p : MatchedPatch g g' x x' l)
    (y : FinePatch g (g.index x) l) (t u : ℕ) (ht : t ≤ l)
    (hy : siteDist (g.index x) (g.index y.val) ≤ t)
    (hu : u + 4 * (g.L + 1) ≤ g.L * (l - t))
    (z : neighbourhood ({y.val} : Finset g.X) u) :
    ((p.singleton y t u ht hy hu).equiv z).val = p.map z.val := by
  exact (liftedSingletonMatch_apply p.legal p.legal' p.margin p.m p.side p.same p.cross
    p.regular p.size y t u ht hy hu z).trans
    (p.map_eq ⟨z.val, fine_neighbourhood_in_patch g p.legal (g.index x) y.val z.val l t u
      ht hu hy ((mem_single_neighbourhood _ _ _).1 z.property)⟩).symm

end MatchedPatch

end SigmaModel.CompactMinimumComparison

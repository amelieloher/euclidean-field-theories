module

public import SigmaModel.Defs.Moves.Match
import SigmaModel.Proofs.Stiff.GraphGrowth.SameGrid
import SigmaModel.Proofs.Stiff.GraphGrowth.CrossGrid
import SigmaModel.Proofs.Stiff.GluedCovariance.Graph
import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Linarith

/-!
# Distances across a matched patch (for `GluedGeometry`, P2:L2764–2782, L2829)

Three general facts about a match of block patches: blocks of far apart fine sites are far apart,
a match does not increase the distance to the changed set (in either direction), and the fine lift
of a match does not decrease distances of fine sites.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.GluedGeometry

/-- Fine sites at distance `d` lie in blocks at distance at most `d / L + 2`. -/
theorem mul_siteDist_index_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    g.L * siteDist (g.index x) (g.index y) ≤ siteDist x y + 2 * g.L := by
  have h := Pred.Distance.finite_index_dist g hg x y
  have h' : (g.L : ℝ) * siteDist (g.index x) (g.index y) ≤ siteDist x y + 2 * g.L := by
    linarith
  exact_mod_cast h'

/-- Neighbouring (or equal) fine sites lie in blocks at distance at most two. -/
theorem siteDist_index_le_two (g : Grid) (hg : g.Legal) (x y : g.X) (h : siteDist x y ≤ 1) :
    siteDist (g.index x) (g.index y) ≤ 2 := by
  have h1 := mul_siteDist_index_le g hg x y
  have hL : 2 ≤ g.L := hg.2.1
  by_contra hc
  have h2 : g.L * 3 ≤ g.L * siteDist (g.index x) (g.index y) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A map of a patch which sends neighbours to neighbours does not increase the distance to a
point of the changed set. -/
private theorem near_image {R R' s : ℕ} [NeZero R] [NeZero R'] {B : Finset (Site R R)}
    (f : neighbourhood B s → Site R' R')
    (hf : ∀ x y : neighbourhood B s, siteDist x.val y.val = 1 → siteDist (f x) (f y) = 1)
    (a y : Site R R) (ha : a ∈ B) (hy : siteDist a y ≤ s)
    (h1 : a ∈ neighbourhood B s) (h2 : y ∈ neighbourhood B s) :
    siteDist (f ⟨a, h1⟩) (f ⟨y, h2⟩) ≤ siteDist a y := by
  have mem : ∀ b, siteDist a b ≤ s → b ∈ neighbourhood B s := fun b hb =>
    GluedGraphGrowth.mem_near.mpr ⟨a, ha, by rwa [Bg.PathGeometry.dist_comm]⟩
  let G : SimpleGraph (Site R R) := SimpleGraph.fromRel fun x y => siteDist x y = 1
  obtain ⟨p, hp⟩ := GluedCovariance.exists_walk_le G id (fun x y h => by
    by_cases he : x = y
    · exact Or.inl he
    · exact Or.inr ⟨he, Or.inl h⟩) a y
  have walk : ∀ {b c : Site R R} (p : G.Walk b c), siteDist a b + p.length ≤ s →
      ∀ (hb : b ∈ neighbourhood B s) (hc : c ∈ neighbourhood B s),
        siteDist (f ⟨b, hb⟩) (f ⟨c, hc⟩) ≤ p.length := by
    intro b c p
    induction p with
    | nil => intro _ _ _; exact ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le
    | @cons u v w h p ih =>
      intro hlen hu hw
      rw [SimpleGraph.Walk.length_cons] at hlen ⊢
      have huv : siteDist u v = 1 :=
        h.2.elim id fun e => (Bg.PathGeometry.dist_comm _ _).trans e
      have hav := Bg.PathGeometry.dist_triangle a u v
      have hv : v ∈ neighbourhood B s := mem v (by omega)
      have h3 := hf ⟨u, hu⟩ ⟨v, hv⟩ huv
      have h4 := ih (by omega) hv hw
      have h5 := Bg.PathGeometry.dist_triangle (f ⟨u, hu⟩) (f ⟨v, hv⟩) (f ⟨w, hw⟩)
      omega
  have haa : siteDist a a = 0 := (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl
  have hlen : siteDist a a + p.length ≤ s := by
    change p.length ≤ siteDist a y at hp
    omega
  exact (walk p hlen h1 h2).trans hp

section

variable {R R' s : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)} {A' : Finset (Site R' R')}
  (m : Match A A' s)

/-- A match sends the `r`-neighbourhood of `A` into that of `A'`, for `r ≤ s`. -/
theorem match_mem_neighbourhood {r : ℕ} (hr : r ≤ s) (y : neighbourhood A s)
    (hy : y.val ∈ neighbourhood A r) : (m.equiv y).val ∈ neighbourhood A' r := by
  obtain ⟨a, ha, hd⟩ := GluedGraphGrowth.mem_near.mp hy
  rw [Bg.PathGeometry.dist_comm] at hd
  have h1 : a ∈ neighbourhood A s := GluedGraphGrowth.mem_near.mpr
    ⟨a, ha, ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le.trans (Nat.zero_le _)⟩
  have h := near_image (fun x => (m.equiv x).val) (fun x y h => (m.adjacency x y).mpr h)
    a y.val ha (hd.trans hr) h1 y.2
  refine GluedGraphGrowth.mem_near.mpr ⟨_, (m.changed ⟨a, h1⟩).mp ha, ?_⟩
  rw [Bg.PathGeometry.dist_comm]
  exact h.trans hd

/-- The inverse of a match sends the `r`-neighbourhood of `A'` into that of `A`, for `r ≤ s`. -/
theorem match_symm_mem_neighbourhood {r : ℕ} (hr : r ≤ s) (y : neighbourhood A' s)
    (hy : y.val ∈ neighbourhood A' r) : (m.equiv.symm y).val ∈ neighbourhood A r := by
  obtain ⟨a, ha, hd⟩ := GluedGraphGrowth.mem_near.mp hy
  rw [Bg.PathGeometry.dist_comm] at hd
  have h1 : a ∈ neighbourhood A' s := GluedGraphGrowth.mem_near.mpr
    ⟨a, ha, ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le.trans (Nat.zero_le _)⟩
  have h := near_image (fun x => (m.equiv.symm x).val)
    (fun x y h => (m.adjacency _ _).mp (by simpa only [Equiv.apply_symm_apply] using h))
    a y.val ha (hd.trans hr) h1 y.2
  have ha' : (m.equiv.symm ⟨a, h1⟩).val ∈ A :=
    (m.changed _).mpr (by rwa [Equiv.apply_symm_apply])
  refine GluedGraphGrowth.mem_near.mpr ⟨_, ha', ?_⟩
  rw [Bg.PathGeometry.dist_comm]
  exact h.trans hd

end

/-- The fine lift of a match does not decrease distances: it is an isometry within one grid and
expands into a much larger grid. -/
theorem siteDist_le_fine {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m) (hg : g.Legal) (hg' : g'.Legal)
    (hLL : g.L = g'.L) (hP : P.GridOffsets) (hs : g.L ≤ s)
    (hsame : m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse)
    (hcross : m.sameGrid = false → 4 * g.fine ≤ g'.fine)
    (x y : {x : g.X // g.index x ∈ neighbourhood A s}) :
    siteDist x.val y.val ≤ siteDist (P.fine x).val (P.fine y).val := by
  cases hm : m.sameGrid
  · have h := GluedGraphGrowth.cross_axis P hg hg' hLL hP hs hm (hcross hm) x y
    rw [GluedGraphGrowth.siteDist_crd, GluedGraphGrowth.siteDist_crd]
    exact Nat.add_le_add (h 0).1 (h 1).1
  · obtain ⟨hfine, hcoarse⟩ := hsame hm
    have e : g' = g := by
      cases g
      cases g'
      simp_all
    subst e
    obtain ⟨T, hT, himg⟩ := GluedGraphGrowth.same_isometry P hg hP hs hm
    rw [himg x, himg y, hT]

end SigmaModel.GluedGeometry

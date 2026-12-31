module

public import SigmaModel.Statements.Stiff.MatchedParts
import SigmaModel.Proofs.Stiff.GluedGeometry.Patch
import SigmaModel.Proofs.Stiff.GraphGrowth.Proof
import SigmaModel.Proofs.Stiff.GraphGrowth.Blocks
import SigmaModel.Proofs.Stiff.GluedCovariance.Graph
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Linarith

/-!
# `GluedGeometry` (p.grad.grids, P2:L2764–2782, L2829)

The common graph near the changed set. The two grids do not increase distances
(`GluedCovariance`), lifted sites are identified by the gluing relation, the changed set is the
same seen from both grids, and a walk of length at most `Ls/20` from the changed set stays in the
first grid: an edge of the second grid at a common site is an edge of the first one, since the fine
lift of the match does not decrease distances (`Patch`).
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel

namespace GluedGeometry

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap g.index id g'.index id m)

/-- A site of the inner patch is the same point of the common graph seen from both grids. -/
private theorem lifted (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) (hi : IsGluing P i i')
    (x : {x : g.X // g.index x ∈ neighbourhood A s})
    (hx : g.index x.val ∈ neighbourhood A (3 * s / 4)) : i' (P.fine x).val = i x.val := by
  rw [hi.1 false x.val, hi.2 false (P.fine x).val]
  exact (Quotient.sound (s := Relation.EqvGen.setoid (glueRel P))
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨false, x, hx, rfl, rfl⟩)))).symm

private theorem mem_change (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) (hi : IsGluing P i i')
    (j : ℕ) (z : Glued P) :
    z ∈ gluedChange P j ↔ ∃ u : g.X, g.index u ∈ neighbourhood A (2 * j + 1) ∧ i u = z := by
  simp only [gluedChange, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    hi.1 false]

private theorem change_right (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) (hi : IsGluing P i i')
    (j : ℕ) (hj : 2 * j + 1 ≤ 3 * s / 4) (x : g'.X) :
    i' x ∈ gluedChange P j ↔ g'.index x ∈ neighbourhood A' (2 * j + 1) := by
  have hs : 2 * j + 1 ≤ s := by omega
  have mono : ∀ (y : g.Y) {r r' : ℕ}, r ≤ r' → y ∈ neighbourhood A r →
      y ∈ neighbourhood A r' := by
    intro y r r' h hy
    obtain ⟨a, ha, hd⟩ := GluedGraphGrowth.mem_near.mp hy
    exact GluedGraphGrowth.mem_near.mpr ⟨a, ha, hd.trans h⟩
  rw [mem_change P i i' hi]
  constructor
  · rintro ⟨u, hu, h⟩
    have hus : g.index u ∈ neighbourhood A s := mono _ hs hu
    have e : (P.fine ⟨u, hus⟩).val = x :=
      i'.injective ((lifted P i i' hi ⟨u, hus⟩ (mono _ hj hu)).trans h)
    have hb : g'.index (P.fine ⟨u, hus⟩).val = (m.equiv ⟨g.index u, hus⟩).val :=
      P.fine_block ⟨u, hus⟩
    rw [← e, hb]
    exact match_mem_neighbourhood m hs ⟨g.index u, hus⟩ hu
  · intro hx
    have hx' : g'.index x ∈ neighbourhood A' s := by
      obtain ⟨a, ha, hd⟩ := GluedGraphGrowth.mem_near.mp hx
      exact GluedGraphGrowth.mem_near.mpr ⟨a, ha, hd.trans hs⟩
    set u := P.fine.symm ⟨x, hx'⟩ with hu
    have hux : (P.fine u).val = x := by rw [hu, Equiv.apply_symm_apply]
    have hb : g'.index x = (m.equiv ⟨g.index u.val, u.2⟩).val := by
      rw [← hux]
      exact P.fine_block u
    have e : m.equiv.symm ⟨g'.index x, hx'⟩ = ⟨g.index u.val, u.2⟩ := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hb
    have hn : g.index u.val ∈ neighbourhood A (2 * j + 1) := by
      have h := match_symm_mem_neighbourhood m hs ⟨g'.index x, hx'⟩ hx
      rwa [e] at h
    refine ⟨u.val, hn, ?_⟩
    rw [← hux]
    exact (lifted P i i' hi u (mono _ hj hn)).symm

/-- At a site deep inside the patch, every edge of the common graph is a step of the first grid. -/
private theorem step_left (hg : g.Legal) (hg' : g'.Legal) (hLL : g.L = g'.L) (hP : P.GridOffsets)
    (hs : g.L ≤ s) (hs8 : 8 ≤ s)
    (hsame : m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse)
    (hcross : m.sameGrid = false → 4 * g.fine ≤ g'.fine)
    (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) (hi : IsGluing P i i') (u : g.X)
    (hu : g.index u ∈ neighbourhood A (s / 4)) (w : Glued P) (h : (gluedGraph P).Adj (i u) w) :
    ∃ u' : g.X, i u' = w ∧ siteDist u u' ≤ 1 := by
  have mono : ∀ (y : g.Y) {r r' : ℕ}, r ≤ r' → y ∈ neighbourhood A r →
      y ∈ neighbourhood A r' := by
    intro y r r' h hy
    obtain ⟨a, ha, hd⟩ := GluedGraphGrowth.mem_near.mp hy
    exact GluedGraphGrowth.mem_near.mpr ⟨a, ha, hd.trans h⟩
  obtain ⟨_, a, b, ha, rfl, hab⟩ := h
  have key : ∀ (t : Bool) (x y : g.X), Stiff.glue P (.inl (t, x)) = i u → siteDist x y = 1 →
      ∃ u' : g.X, i u' = Stiff.glue P (.inl (t, y)) ∧ siteDist u u' ≤ 1 := by
    intro t x y hx hxy
    obtain rfl : x = u := i.injective ((hi.1 t x).trans hx)
    exact ⟨y, hi.1 t y, hxy.le⟩
  have key' : ∀ (t : Bool) (x y : g'.X), Stiff.glue P (.inr (t, x)) = i u → siteDist x y = 1 →
      ∃ u' : g.X, i u' = Stiff.glue P (.inr (t, y)) ∧ siteDist u u' ≤ 1 := by
    intro t x y hx hxy
    have hus : g.index u ∈ neighbourhood A s := mono _ (by omega) hu
    have hlift := lifted P i i' hi ⟨u, hus⟩ (mono _ (by omega) hu)
    have hxu : x = (P.fine ⟨u, hus⟩).val :=
      i'.injective ((hi.2 t x).trans (hx.trans hlift.symm))
    have hxb : g'.index x ∈ neighbourhood A' (s / 4) := by
      have hb : g'.index (P.fine ⟨u, hus⟩).val = (m.equiv ⟨g.index u, hus⟩).val :=
        P.fine_block ⟨u, hus⟩
      rw [hxu, hb]
      exact match_mem_neighbourhood m (by omega) ⟨g.index u, hus⟩ hu
    have hyb : g'.index y ∈ neighbourhood A' (s / 4 + 2) := by
      obtain ⟨c, hc, hd⟩ := GluedGraphGrowth.mem_near.mp hxb
      have h2 := siteDist_index_le_two g' hg' y x
        ((Bg.PathGeometry.dist_comm y x).trans hxy).le
      have h3 := Bg.PathGeometry.dist_triangle (g'.index y) (g'.index x) c
      exact GluedGraphGrowth.mem_near.mpr ⟨c, hc, by omega⟩
    have hys : g'.index y ∈ neighbourhood A' s := by
      obtain ⟨c, hc, hd⟩ := GluedGraphGrowth.mem_near.mp hyb
      exact GluedGraphGrowth.mem_near.mpr ⟨c, hc, by omega⟩
    set u' := P.fine.symm ⟨y, hys⟩ with hu'
    have huy : (P.fine u').val = y := by rw [hu', Equiv.apply_symm_apply]
    have hd : siteDist u u'.val ≤ 1 := by
      have h := siteDist_le_fine P hg hg' hLL hP hs hsame hcross ⟨u, hus⟩ u'
      rw [huy, ← hxu, hxy] at h
      exact h
    have hu3 : g.index u'.val ∈ neighbourhood A (3 * s / 4) := by
      obtain ⟨c, hc, hdc⟩ := GluedGraphGrowth.mem_near.mp hu
      have h2 := siteDist_index_le_two g hg u'.val u
        ((Bg.PathGeometry.dist_comm u'.val u).le.trans hd)
      have h3 := Bg.PathGeometry.dist_triangle (g.index u'.val) (g.index u) c
      exact GluedGraphGrowth.mem_near.mpr ⟨c, hc, by omega⟩
    refine ⟨u'.val, ?_, hd⟩
    rw [← lifted P i i' hi u' hu3, huy]
    exact hi.2 t y
  rcases a with ⟨t, x⟩ | ⟨t, x⟩ <;> rcases b with ⟨t', y⟩ | ⟨t', y⟩ <;>
    simp only [fineAdj, or_self] at hab
  · have h : t = t' ∧ siteDist x y = 1 := by
      rcases hab with h | h
      · exact h
      · exact ⟨h.1.symm, (Bg.PathGeometry.dist_comm x y).trans h.2⟩
    obtain ⟨rfl, hxy⟩ := h
    exact key t x y ha hxy
  · have h : t = t' ∧ siteDist x y = 1 := by
      rcases hab with h | h
      · exact h
      · exact ⟨h.1.symm, (Bg.PathGeometry.dist_comm x y).trans h.2⟩
    obtain ⟨rfl, hxy⟩ := h
    exact key' t x y ha hxy

/-- A walk of length at most `Ls/20` from the changed set stays in the inner quarter of the
first grid. -/
private theorem ball_left (hg : g.Legal) (hg' : g'.Legal) (hLL : g.L = g'.L) (hP : P.GridOffsets)
    (j : ℕ) (hj : 1000 * (j + g.L + 2) ≤ 2 * s + 1)
    (hsame : m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse)
    (hcross : m.sameGrid = false → 4 * g.fine ≤ g'.fine)
    (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) (hi : IsGluing P i i') (v : g.X)
    (hv : g.index v ∈ neighbourhood A (2 * j + 1)) (z x : Glued P)
    (p : (gluedGraph P).Walk z x) (u : g.X) (hu : i u = z)
    (hlen : 20 * (siteDist u v + p.length) ≤ g.L * s) :
    ∃ u' : g.X, g.index u' ∈ neighbourhood A (s / 4) ∧ i u' = x := by
  have hL : 2 ≤ g.L := hg.2.1
  have deep : ∀ w : g.X, 20 * siteDist w v ≤ g.L * s →
      g.index w ∈ neighbourhood A (s / 4) := by
    intro w hw
    have h1 := mul_siteDist_index_le g hg w v
    have h2 : g.L * (20 * siteDist (g.index w) (g.index v)) ≤ g.L * (s + 40) := by
      rw [Nat.mul_add, Nat.mul_left_comm]
      omega
    have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
    obtain ⟨c, hc, hd⟩ := GluedGraphGrowth.mem_near.mp hv
    have h4 := Bg.PathGeometry.dist_triangle (g.index w) (g.index v) c
    exact GluedGraphGrowth.mem_near.mpr ⟨c, hc, by omega⟩
  induction p generalizing u with
  | nil => exact ⟨u, deep u (by simp only [SimpleGraph.Walk.length_nil] at hlen; omega), hu⟩
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons] at hlen
    obtain ⟨u', hu', hd⟩ := step_left P hg hg' hLL hP (by omega) (by omega) hsame hcross
      i i' hi u (deep u (by omega)) b (hu ▸ h)
    have h1 := Bg.PathGeometry.dist_triangle u' u v
    rw [Bg.PathGeometry.dist_comm u' u] at h1
    exact ih u' hu' (by omega)

/-- `p.grad.grids`, the geometry of the common graph, P2:L2764–2782, L2829. -/
theorem proof : GluedGeometry.Stmt := by
  intro g g' hg hg' hLL A A' s j m hA hj hsame hcross P hP i i' hi
  have hs : g.L ≤ s := by omega
  refine ⟨GluedCovariance.dist_left_le P i i' hi, GluedCovariance.dist_right_le P i i' hi,
    lifted P i i' hi, fun x => ?_, change_right P i i' hi j (by omega), fun x hx => ?_⟩
  · rw [mem_change P i i' hi]
    exact ⟨fun ⟨u, hu, h⟩ => i.injective h ▸ hu, fun h => ⟨x, h, rfl⟩⟩
  · obtain ⟨y, hy, hd⟩ := hx
    obtain ⟨v, hv, rfl⟩ := (mem_change P i i' hi j y).mp hy
    obtain ⟨_, _, hgraph⟩ := GluedGraphGrowth.proof
    have hconn := (hgraph g g' hg hg' hLL A A' hA s hs m hsame hcross P hP).2.2.1
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (i v) x
    rw [SimpleGraph.dist_comm, ← hp] at hd
    have h0 : siteDist v v = 0 := (Bg.PathGeometry.dist_zero_iff v v).mpr rfl
    exact ball_left P hg hg' hLL hP j hj hsame (fun h => (hcross h).1) i i' hi v hv (i v) x p v
      rfl (by rw [h0, Nat.zero_add]; exact hd)

end GluedGeometry

end SigmaModel

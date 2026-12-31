module

public import SigmaModel.Defs.Stiff.Glued
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# GluedCovariance: graph distances in the common graph (P2:L2762–2784)

A grid inside the common graph does not increase distances: the graph distance of the images of
two fine sites is at most their torus distance. A connected graph gives a pseudometric.
-/

public section

namespace SigmaModel.GluedCovariance

open SigmaModel.Compact SigmaModel.Stiff

private theorem natAbs_cast_le {a : ℕ} (n : ℤ) : ((n : ZMod a).valMinAbs).natAbs ≤ n.natAbs := by
  have h := Bg.PathGeometry.dist_le_of_reduce (t := a) (w := a) (0, 0) ((n : ZMod a), 0) ![n, 0]
    (Prod.ext (by simp [Bg.reduceSite]) (by simp [Bg.reduceSite]))
  simpa [siteDist, ZMod.natAbs_valMinAbs_neg] using h

/-- One step of a shortest path on a torus. -/
private theorem exists_closer {a : ℕ} (x y : Site a a) (h : siteDist x y ≠ 0) :
    ∃ z : Site a a, siteDist x z ≤ 1 ∧ siteDist z y < siteDist x y := by
  have hstep : ∀ u v : ZMod a, (u - v).valMinAbs ≠ 0 →
      ∃ w : ZMod a, (u - w).valMinAbs.natAbs ≤ 1 ∧
        (w - v).valMinAbs.natAbs < (u - v).valMinAbs.natAbs := by
    intro u v huv
    set k := (u - v).valMinAbs with hk
    refine ⟨u - (k.sign : ZMod a), ?_, ?_⟩
    · rw [sub_sub_cancel]
      refine (natAbs_cast_le _).trans ?_
      rw [Int.natAbs_sign_of_ne_zero huv]
    · have e : u - (k.sign : ZMod a) - v = ((k - k.sign : ℤ) : ZMod a) := by
        rw [Int.cast_sub, hk, ZMod.coe_valMinAbs]
        ring
      rw [e]
      refine (natAbs_cast_le _).trans_lt ?_
      rcases lt_trichotomy k 0 with hn | hz | hp
      · rw [Int.sign_eq_neg_one_of_neg hn]
        omega
      · exact absurd hz huv
      · rw [Int.sign_eq_one_of_pos hp]
        omega
  by_cases h1 : (x.1 - y.1).valMinAbs = 0
  · have h2 : (x.2 - y.2).valMinAbs ≠ 0 := fun h2 => h (by simp [siteDist, h1, h2])
    obtain ⟨w, hw1, hw2⟩ := hstep _ _ h2
    refine ⟨(x.1, w), ?_, ?_⟩
    · simpa [siteDist] using hw1
    · exact Nat.add_lt_add_left hw2 _
  · obtain ⟨w, hw1, hw2⟩ := hstep _ _ h1
    refine ⟨(w, x.2), ?_, ?_⟩
    · simpa [siteDist] using hw1
    · exact Nat.add_lt_add_right hw2 _

/-- A map of a torus which sends neighbours to equal or adjacent vertices does not increase
distances. -/
theorem exists_walk_le {V : Type*} (G : SimpleGraph V) {a : ℕ} (f : Site a a → V)
    (hf : ∀ x y, siteDist x y = 1 → f x = f y ∨ G.Adj (f x) (f y)) (x y : Site a a) :
    ∃ p : G.Walk (f x) (f y), p.length ≤ siteDist x y := by
  induction hn : siteDist x y using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h0 : siteDist x y = 0
    · obtain rfl := (Bg.PathGeometry.dist_zero_iff x y).mp h0
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    obtain ⟨z, hz1, hz2⟩ := exists_closer x y h0
    have htri := Bg.PathGeometry.dist_triangle x z y
    have hxz : siteDist x z = 1 := by omega
    obtain ⟨p, hp⟩ := ih (siteDist z y) (by omega) z rfl
    rcases hf x z hxz with he | he
    · exact ⟨p.copy he.symm rfl, by rw [SimpleGraph.Walk.length_copy]; omega⟩
    · exact ⟨SimpleGraph.Walk.cons he p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap g.index id g'.index id m)

private theorem glued_adj {u v : Endpoint g g'} (h : fineAdj u v) :
    Stiff.glue P u = Stiff.glue P v ∨
      (gluedGraph P).Adj (Stiff.glue P u) (Stiff.glue P v) := by
  by_cases he : Stiff.glue P u = Stiff.glue P v
  · exact Or.inl he
  · exact Or.inr ⟨he, u, v, rfl, rfl, Or.inl h⟩

theorem dist_left_le (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) (hi : IsGluing P i i')
    (x y : g.X) : (gluedGraph P).dist (i x) (i y) ≤ siteDist x y := by
  obtain ⟨p, hp⟩ := exists_walk_le (gluedGraph P) i (fun u v huv => by
    rw [hi.1 false u, hi.1 false v]
    exact glued_adj P ⟨rfl, huv⟩) x y
  exact (SimpleGraph.dist_le p).trans hp

theorem dist_right_le (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) (hi : IsGluing P i i')
    (x y : g'.X) : (gluedGraph P).dist (i' x) (i' y) ≤ siteDist x y := by
  obtain ⟨p, hp⟩ := exists_walk_le (gluedGraph P) i' (fun u v huv => by
    rw [hi.2 false u, hi.2 false v]
    exact glued_adj P ⟨rfl, huv⟩) x y
  exact (SimpleGraph.dist_le p).trans hp

/-- The pseudometric of a connected graph. -/
@[expose, reducible] noncomputable def graphMetric {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : PseudoMetricSpace V where
  dist x y := (G.dist x y : ℝ)
  dist_self x := by simp
  dist_comm x y := by rw [SimpleGraph.dist_comm]
  dist_triangle x y z := by
    exact_mod_cast hG.dist_triangle (u := x) (v := y) (w := z)

end SigmaModel.GluedCovariance

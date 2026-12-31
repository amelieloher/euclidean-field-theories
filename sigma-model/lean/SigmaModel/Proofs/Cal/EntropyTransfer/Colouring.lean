module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Geometry
public import SigmaModel.Proofs.Stiff.HistoryInput.Geometry
public import SigmaModel.Proofs.Prob.Graph.Color

/-!
# Colouring the windows of one level
Used for `CalEntropyTransfer` and `CalEntropyChordTransfer`, P2:L4754: windows of bounded diameter
and multiplicity after projection to the last level split into a number of families, bounded
independently of the grid and of the number of windows, with disjoint enlargements in each.
-/

public section

namespace SigmaModel.CalEntropyTransfer

open Compact Stiff Cal CalRestrictedCoupling

variable {s : Schedule} {hs : s.Valid}

/-- One block map does not expand distances which are at least four. -/
theorem dist_index_le (g : Grid) (hg : g.Legal) (x y : g.X) (d : ℕ) (hd : 4 ≤ d)
    (h : siteDist x y ≤ d) : siteDist (g.index x) (g.index y) ≤ d := by
  have hL : 2 ≤ g.L := hg.2.1
  have h2 := Pred.Distance.finite_index_dist g hg x y
  have h3 : g.L * siteDist (g.index x) (g.index y) ≤ siteDist x y + 2 * g.L := by
    have h' : (g.L : ℝ) * siteDist (g.index x) (g.index y) ≤ siteDist x y + 2 * g.L := by
      linarith
    exact_mod_cast h'
  have h4 : 2 * siteDist (g.index x) (g.index y) ≤ siteDist x y + 4 := by
    rcases le_total (siteDist (g.index x) (g.index y)) 2 with hsmall | hbig
    · omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hbig
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hL
      rw [hm, hl] at h3
      have : l * m + 2 * m + 2 * l + 4 ≤ siteDist x y + 2 * l + 4 := by
        have e : (2 + l) * (2 + m) = l * m + 2 * m + 2 * l + 4 := by ring
        omega
      rw [hm]
      omega
  omega

/-- The ancestor map does not expand distances beyond the block constant. -/
theorem dist_ancestor_last_le (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal) :
    ∀ (e : ℕ) (i : Fin (s.J+1)), s.J - i.val = e → ∀ (x y : s.LevelSite true i) (d : ℕ),
      4 ≤ d → siteDist x y ≤ d →
      siteDist (Cal.ancestor s true i (Fin.last s.J) x)
        (Cal.ancestor s true i (Fin.last s.J) y) ≤ d := by
  intro e
  induction e with
  | zero =>
    intro i hi x y d _ h
    obtain rfl : i = Fin.last s.J := Fin.ext (by
      have := i.isLt
      simp only [Fin.val_last]
      omega)
    rwa [ancestor_self hs, ancestor_self hs]
  | succ e ih =>
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k : Fin s.J, i = k.castSucc :=
      ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
    intro x y d hd h
    have hk : k.val < (Fin.last s.J).val := k.isLt
    rw [ancestor_step k (hleg k) _ hk, ancestor_step k (hleg k) _ hk]
    rw [Fin.val_castSucc] at hi
    refine ih k.succ (by rw [Fin.val_succ]; omega) _ _ d hd ?_
    exact dist_index_le (s.grid hs true k) (hleg k) x y d hd h

/-- A ball of radius `r` has at most `(2r+1)²` sites. -/
theorem card_near_le {R : ℕ} [NeZero R] (z : Site R R) (r : ℕ) :
    (Finset.univ.filter fun y => siteDist z y ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h : (Finset.univ.filter fun y => siteDist z y ≤ r) ⊆ Compact.ball z r := fun y hy =>
    CompactHistoryInput.mem_ball_of_siteDist (Finset.mem_filter.mp hy).2
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_range, sq]

/-- The number of colours for windows of diameter `diam` and multiplicity `mult` at radius
`radius`. -/
@[expose] def colours (diam mult radius : ℕ) : ℕ :=
  mult * (2 * (diam + max (6 * radius) 4) + 1) ^ 2 + 1

/-- Greedy colouring: windows of one colour have disjoint enlargements by `3 radius`,
P2:L4754. -/
theorem exists_colouring (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal) (c : Fin (s.J+1))
    [NeZero (s.sideAt true c)] {m : ℕ} (B : Fin m → Finset (s.LevelSite true c))
    (diam mult radius : ℕ) (hne : ∀ a, (B a).Nonempty)
    (hdiam : ∀ a, Hist.setDiameter ((B a).image (Cal.ancestor s true c (Fin.last s.J))) ≤ diam)
    (hmult : ∀ y : s.LevelSite true (Fin.last s.J),
      (Finset.univ.filter fun a =>
        y ∈ (B a).image (Cal.ancestor s true c (Fin.last s.J))).card ≤ mult) :
    ∃ col : Fin m → Fin (colours diam mult radius), ∀ a b, a ≠ b → col a = col b →
      Disjoint (Compact.neighbourhood (B a) (3*radius))
        (Compact.neighbourhood (B b) (3*radius)) := by
  classical
  have := s.levelNeZero hs true (Fin.last s.J)
  let G : SimpleGraph (Fin m) :=
    { Adj := fun a b => a ≠ b ∧ ¬ Disjoint (Compact.neighbourhood (B a) (3*radius))
        (Compact.neighbourhood (B b) (3*radius))
      symm := ⟨fun a b h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hdeg : ∀ a, G.degree a ≤ mult * (2 * (diam + max (6 * radius) 4) + 1) ^ 2 := by
    intro a
    set Bend := fun a => (B a).image (Cal.ancestor s true c (Fin.last s.J)) with hBend
    obtain ⟨y0, hy0⟩ : (Bend a).Nonempty := (hne a).image _
    let U := Finset.univ.filter fun y : s.LevelSite true (Fin.last s.J) =>
      siteDist y0 y ≤ diam + max (6 * radius) 4
    have hsub : G.neighborFinset a ⊆
        U.biUnion fun y => Finset.univ.filter fun b => y ∈ Bend b := by
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      obtain ⟨z, hza, hzb⟩ := Finset.not_disjoint_iff.mp hb.2
      obtain ⟨x, hx, hzx⟩ := mem_near.mp hza
      obtain ⟨x', hx', hzx'⟩ := mem_near.mp hzb
      have hxx : siteDist x x' ≤ max (6 * radius) 4 := by
        have h := Bg.PathGeometry.dist_triangle x z x'
        rw [Bg.PathGeometry.dist_comm x z] at h
        omega
      have hcontract := dist_ancestor_last_le hleg _ c rfl x x' _ (le_max_right _ _) hxx
      have hdiama : siteDist y0 (Cal.ancestor s true c (Fin.last s.J) x) ≤ diam := by
        refine le_trans ?_ (hdiam a)
        unfold Hist.setDiameter
        refine le_trans ?_ (Finset.le_sup hy0)
        exact Finset.le_sup (f := fun y' => siteDist y0 y') (Finset.mem_image_of_mem _ hx)
      refine Finset.mem_biUnion.mpr ⟨Cal.ancestor s true c (Fin.last s.J) x', ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Bg.PathGeometry.dist_triangle _ _ _).trans (add_le_add hdiama hcontract)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hx'⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul U _ mult fun y _ => hmult y).trans ?_
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_near_le _ _)
  obtain ⟨col⟩ := ProbGraphColor.proof (Fin m) G _ hdeg
  refine ⟨col, fun a b hab hc => ?_⟩
  by_contra h
  exact col.valid (show G.Adj a b from ⟨hab, h⟩) hc

end SigmaModel.CalEntropyTransfer

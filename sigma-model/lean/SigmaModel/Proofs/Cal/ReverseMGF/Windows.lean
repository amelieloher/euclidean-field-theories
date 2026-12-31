module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Proofs.Compact.GridFacts.Intervals
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Hist.Log.Tools

/-!
# Windows at bounded depth, for `CalReverseMGF` (P2:L4729–4735)

Windows are bounded on the coarsest grid. At depth at most `k` their diameters, cardinalities and
overlaps at their own level are bounded in terms of `k`, the block side and the bounds there.
-/

@[expose] public section

namespace SigmaModel.CalReverseMGF

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {ref : Bool}

/-- The diameter bound of a window `m` levels below the coarsest grid. -/
def levelBound (L diam : ℕ) : ℕ → ℕ
  | 0 => diam
  | m+1 => (L+1)*(levelBound L diam m + 4)

theorem levelBound_monotone (L diam : ℕ) : Monotone (levelBound L diam) := by
  refine monotone_nat_of_le_succ fun m => ?_
  calc levelBound L diam m ≤ levelBound L diam m + 4 := Nat.le_add_right _ _
    _ ≤ (L+1)*(levelBound L diam m + 4) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- A fold over the levels from `i` begins with the step at `i`. -/
theorem foldl_levels_succ {β : Type*} (step : ℕ → β → β) (i n : ℕ) (b : β) :
    (List.range (n+1)).foldl (fun a k => step (i+k) a) b =
      (List.range n).foldl (fun a k => step (i+1+k) a) (step i b) := by
  have h : ∀ k, i + Nat.succ k = i+1+k := fun k => by omega
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  rw [Nat.add_zero]
  congr 1
  funext a k
  rw [h]

/-- The ancestor is computed one level at a time, starting with the grid index. -/
theorem ancestor_step (i : Fin s.J) (hg : (s.grid hs ref i).Legal) (j : Fin (s.J+1))
    (hij : i.val + 1 ≤ j.val) (x : s.LevelSite ref i.castSucc) :
    Cal.ancestor s ref i.castSucc j x =
      Cal.ancestor s ref i.succ j ((s.grid hs ref i).index x) := by
  have hn : j.val - i.val = (j.val - (i.val+1)) + 1 := by omega
  have : NeZero (s.sideAt ref i.val) := s.levelNeZero hs ref i.castSucc
  have hval : ∀ z : ZMod (s.grid hs ref i).fine,
      ((axisIndex (s.grid hs ref i).L (s.grid hs ref i).remainder z.val :
        ZMod (s.grid hs ref i).coarse)).val =
        axisIndex (s.grid hs ref i).L (s.grid hs ref i).remainder z.val := fun z =>
    ZMod.val_natCast_of_lt (CompactGridFacts.axisIndex_lt hg (ZMod.val_lt z))
  let step : ℕ → ℕ × ℕ → ℕ × ℕ := fun l a =>
    (axisIndex s.L (s.sideAt ref l - s.L*s.sideAt ref (l+1)) a.1,
      axisIndex s.L (s.sideAt ref l - s.L*s.sideAt ref (l+1)) a.2)
  have hstart : step i.val (x.1.val, x.2.val) =
      (((s.grid hs ref i).index x).1.val, ((s.grid hs ref i).index x).2.val) :=
    (Prod.ext (hval x.1) (hval x.2)).symm
  have key := foldl_levels_succ step i.val (j.val - (i.val+1)) (x.1.val, x.2.val)
  rw [← hn, hstart] at key
  exact congrArg (fun z : ℕ × ℕ =>
    (((z.1 : ZMod (s.sideAt ref j)), (z.2 : ZMod (s.sideAt ref j))) : s.LevelSite ref j)) key

theorem ancestor_top (hs : s.Valid) (x : s.LevelSite ref (Fin.last s.J)) :
    Cal.ancestor s ref (Fin.last s.J) (Fin.last s.J) x = x := by
  have : NeZero (s.sideAt ref s.J) := s.levelNeZero hs ref (Fin.last s.J)
  unfold Cal.ancestor
  simp only [Fin.val_last, Nat.sub_self, List.range_zero, List.foldl_nil]
  exact Prod.ext (ZMod.natCast_zmod_val (n := s.sideAt ref s.J) x.1)
    (ZMod.natCast_zmod_val (n := s.sideAt ref s.J) x.2)

/-- Sites whose ancestors on the coarsest grid are close are close. -/
theorem siteDist_le_levelBound (hs : s.Valid) (hL : ∀ i : Fin s.J, (s.grid hs ref i).Legal)
    (diam : ℕ) :
    ∀ (m : ℕ) (i : Fin (s.J+1)), s.J - i.val = m → ∀ x y : s.LevelSite ref i,
      siteDist (Cal.ancestor s ref i (Fin.last s.J) x)
        (Cal.ancestor s ref i (Fin.last s.J) y) ≤ diam →
      siteDist x y ≤ levelBound s.L diam m := by
  intro m
  induction m with
  | zero =>
    intro i hi x y h
    have hi' : i = Fin.last s.J := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    subst hi'
    rwa [ancestor_top hs x, ancestor_top hs y] at h
  | succ m ih =>
    intro i hi x y h
    have hlt : i.val < s.J := by omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin s.J, i = k.castSucc := ⟨⟨i.val, hlt⟩, rfl⟩
    have hk : k.val + 1 ≤ (Fin.last s.J).val := by
      have := k.isLt; simp only [Fin.val_last]; omega
    rw [ancestor_step k (hL k) _ hk, ancestor_step k (hL k) _ hk] at h
    have h' := ih k.succ (by simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; omega) _ _ h
    have h2 := CompactMinimumComparison.fine_dist_le (s.grid hs ref k) (hL k) x y
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h' 4))

/-- Diameter, cardinality and overlap of the windows at a level of depth at most `k`. -/
theorem windows_bounds (hs : s.Valid) (hL : ∀ i : Fin s.J, (s.grid hs ref i).Legal)
    (i : Fin (s.J+1)) {k diam mult m : ℕ} (hk : s.J - i.val ≤ k)
    (A : Fin m → Finset (s.LevelSite ref i)) (hne : ∀ a, (A a).Nonempty)
    (hdiam : ∀ a, letI := s.levelNeZero hs ref (Fin.last s.J)
      Hist.setDiameter (R := s.sideAt ref (Fin.last s.J))
        ((A a).image (Cal.ancestor s ref i (Fin.last s.J))) ≤ diam)
    (hmult : ∀ y : s.LevelSite ref (Fin.last s.J),
      (Finset.univ.filter fun a =>
        y ∈ (A a).image (Cal.ancestor s ref i (Fin.last s.J))).card ≤ mult) :
    (∀ a, ∀ x ∈ A a, ∀ y ∈ A a, siteDist x y ≤ levelBound s.L diam k) ∧
    (∀ a, (A a).card ≤ (2*levelBound s.L diam k + 1)^2) ∧
    (∀ x, (Finset.univ.filter fun a => x ∈ A a).card ≤ mult) := by
  have : NeZero (s.sideAt ref i) := s.levelNeZero hs ref i
  have : NeZero (s.sideAt ref (Fin.last s.J)) := s.levelNeZero hs ref (Fin.last s.J)
  have hd : ∀ a, ∀ x ∈ A a, ∀ y ∈ A a, siteDist x y ≤ levelBound s.L diam k := by
    intro a x hx y hy
    refine (siteDist_le_levelBound hs hL diam _ i rfl x y ?_).trans
      (levelBound_monotone _ _ hk)
    have hx' := Finset.mem_image_of_mem (Cal.ancestor s ref i (Fin.last s.J)) hx
    have hy' := Finset.mem_image_of_mem (Cal.ancestor s ref i (Fin.last s.J)) hy
    have h := hdiam a
    unfold Hist.setDiameter at h
    exact (Finset.le_sup (f := fun y => siteDist (Cal.ancestor s ref i (Fin.last s.J) x) y)
      hy').trans ((Finset.le_sup (f := fun x => ((A a).image
      (Cal.ancestor s ref i (Fin.last s.J))).sup fun y => siteDist x y) hx').trans h)
  refine ⟨hd, fun a => ?_, fun x => ?_⟩
  · obtain ⟨x0, hx0⟩ := hne a
    have hsub : A a ⊆ Compact.neighbourhood {x0} (levelBound s.L diam k) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0, Finset.mem_singleton_self _,
        hd a x hx x0 hx0⟩
    refine (Finset.card_le_card hsub).trans ((HistLog.card_neighbourhood_le _ _).trans ?_)
    simp
  · refine le_trans (Finset.card_le_card fun a ha => ?_)
      (hmult (Cal.ancestor s ref i (Fin.last s.J) x))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).2⟩

/-- Cardinality and overlap of the sets of blocks of the windows. -/
theorem blocks_bounds {g : Grid} (hg : g.Legal) {m N mult : ℕ} (A : Fin m → Finset g.X)
    (hcard : ∀ a, (A a).card ≤ N)
    (hmult : ∀ x, (Finset.univ.filter fun a => x ∈ A a).card ≤ mult) :
    (∀ a, ((A a).image g.index).card ≤ N) ∧
    (∀ z, (Finset.univ.filter fun a => z ∈ (A a).image g.index).card ≤ (g.L+1)^2 * mult) := by
  classical
  refine ⟨fun a => Finset.card_image_le.trans (hcard a), fun z => ?_⟩
  have hsub : (Finset.univ.filter fun a => z ∈ (A a).image g.index) ⊆
      (g.block z).biUnion fun x => Finset.univ.filter fun a => x ∈ A a := by
    intro a ha
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ mult fun x _ => hmult x).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (CompactMargins.block_card g hg z)

end SigmaModel.CalReverseMGF

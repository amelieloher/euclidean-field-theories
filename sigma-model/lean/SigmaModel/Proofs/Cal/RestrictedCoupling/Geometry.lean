module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Statements.Cal.Failures
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Proofs.Compact.GridFacts.Intervals
public import SigmaModel.Proofs.Hist.WordCount.Lattice

/-!
# Geometry of the windows of one step
For `CalRestrictedCoupling`, P2:L4780–4793: the labels which meet a window have patches inside the
enlarged window, and a diameter measured at the terminal level bounds the diameter at a finer level.
-/

public section

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist Stiff

section Patches

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

theorem mem_near {A : Finset (Site R R)} {r : ℕ} {x : Site R R} :
    x ∈ Compact.neighbourhood A r ↔ ∃ y ∈ A, siteDist x y ≤ r := by
  simp [Compact.neighbourhood]

omit [DecidableEq X] [DecidableEq Y] in
theorem patch_subset_near (h : RuleProperties d C P c₀ cPath) {A : Finset (Site R R)}
    {radius : ℕ} (hρ : 4 * ⌈logarithmic C P d.b⌉₊ ≤ radius) {j : J}
    (hj : j ∈ Cal.selectNear d A radius) :
    (d.rules j).patch ⊆ Compact.neighbourhood A (2 * radius) := by
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hj).2
  rw [Finset.mem_inter] at hz
  obtain ⟨y, hy, hzy⟩ := mem_near.mp hz.2
  intro w hw
  refine mem_near.mpr ⟨y, hy, ?_⟩
  have h1 := HistoryWordCount.siteDist_le_of_mem_ball (h.patch j hw)
  have h2 := HistoryWordCount.siteDist_le_of_mem_ball (h.patch j hz.1)
  have h3 := Bg.PathGeometry.dist_triangle w (d.rules j).centre y
  have h4 := Bg.PathGeometry.dist_triangle (d.rules j).centre z y
  rw [Bg.PathGeometry.dist_comm w (d.rules j).centre] at h3
  omega

/-- The set of sites read by a window and the patches of its selection. -/
@[expose] def windowHull (d : StepData X Y (Site R R) J n) (A : Finset (Site R R))
    (radius : ℕ) : Finset (Site R R) :=
  A ∪ (Cal.selectNear d A radius).biUnion fun j => (d.rules j).patch

omit [DecidableEq X] [DecidableEq Y] in
theorem windowHull_subset (h : RuleProperties d C P c₀ cPath) {A : Finset (Site R R)}
    {radius : ℕ} (hρ : 4 * ⌈logarithmic C P d.b⌉₊ ≤ radius) :
    windowHull d A radius ⊆ Compact.neighbourhood A (2 * radius) := by
  refine Finset.union_subset (fun x hx => mem_near.mpr ⟨x, hx, ?_⟩)
    (Finset.biUnion_subset.mpr fun j hj => patch_subset_near h hρ hj)
  simp [siteDist]

theorem near_mono {A : Finset (Site R R)} {r r' : ℕ} (h : r ≤ r') :
    Compact.neighbourhood A r ⊆ Compact.neighbourhood A r' := fun _ hx => by
  obtain ⟨y, hy, hxy⟩ := mem_near.mp hx
  exact mem_near.mpr ⟨y, hy, hxy.trans h⟩

end Patches

section Levels

variable {s : Schedule} {hs : s.Valid} {ref : Bool}

theorem ancestor_self (hs : s.Valid) (i : Fin (s.J+1)) (x : s.LevelSite ref i) :
    Cal.ancestor s ref i i x = x := by
  have := s.levelNeZero hs ref i
  unfold Cal.ancestor
  simp only [Nat.sub_self, List.range_zero, List.foldl_nil]
  exact Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)

theorem ancestor_step (k : Fin s.J) (hk : (s.grid hs ref k).Legal) (j : Fin (s.J+1))
    (hj : k.val < j.val) (x : s.LevelSite ref k.castSucc) :
    Cal.ancestor s ref k.castSucc j x =
      Cal.ancestor s ref k.succ j ((s.grid hs ref k).index x) := by
  have : NeZero (s.sideAt ref (k.val+1)) := (s.grid hs ref k).coarse_pos
  have : NeZero (s.sideAt ref k.val) := (s.grid hs ref k).fine_pos
  have hlt : ∀ a : ℕ, a < s.sideAt ref k.val →
      axisIndex s.L (s.sideAt ref k.val - s.L * s.sideAt ref (k.val+1)) a <
        s.sideAt ref (k.val+1) :=
    fun a ha => CompactGridFacts.axisIndex_lt (g := s.grid hs ref k) hk ha
  have h1 := hlt x.1.val (ZMod.val_lt (n := s.sideAt ref k.val) x.1)
  have h2 := hlt x.2.val (ZMod.val_lt (n := s.sideAt ref k.val) x.2)
  have hn : j.val - k.val = (j.val - (k.val+1)) + 1 := by omega
  unfold Cal.ancestor
  simp only [Fin.val_castSucc, Fin.val_succ, hn, List.range_succ_eq_map, List.foldl_cons,
    List.foldl_map, Nat.add_zero, Grid.index]
  change _ = (fun a : ℕ × ℕ => (((a.1 : ZMod (s.sideAt ref j))), (a.2 : ZMod (s.sideAt ref j))))
    (List.foldl _ (ZMod.val (n := s.sideAt ref (k.val+1))
        (axisIndex s.L (s.sideAt ref k.val - s.L * s.sideAt ref (k.val+1)) x.1.val : ZMod _),
      ZMod.val (n := s.sideAt ref (k.val+1))
        (axisIndex s.L (s.sideAt ref k.val - s.L * s.sideAt ref (k.val+1)) x.2.val : ZMod _)) _)
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2]
  simp only [Nat.succ_eq_add_one, Nat.add_right_comm k.val, Nat.add_assoc]

/-- The bound on a fine distance after `k` changes of level. -/
@[expose] def spread (L diam : ℕ) : ℕ → ℕ
  | 0 => diam
  | k+1 => (L+1) * (spread L diam k + 4)

theorem spread_mono (L diam : ℕ) : Monotone (spread L diam) := by
  refine monotone_nat_of_le_succ fun k => ?_
  change spread L diam k ≤ (L+1) * (spread L diam k + 4)
  exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos L))

theorem dist_le_spread (hleg : ∀ k : Fin s.J, (s.grid hs ref k).Legal) (diam : ℕ) :
    ∀ (e : ℕ) (i : Fin (s.J+1)), s.J - i.val = e → ∀ x y : s.LevelSite ref i,
      siteDist (Cal.ancestor s ref i (Fin.last s.J) x)
        (Cal.ancestor s ref i (Fin.last s.J) y) ≤ diam → siteDist x y ≤ spread s.L diam e := by
  intro e
  induction e with
  | zero =>
    intro i hi x y hxy
    obtain rfl : i = Fin.last s.J := Fin.ext (by
      have := i.isLt
      simp only [Fin.val_last]
      omega)
    rwa [ancestor_self hs, ancestor_self hs] at hxy
  | succ e ih =>
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k : Fin s.J, i = k.castSucc :=
      ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
    intro x y hxy
    have hk : k.val < (Fin.last s.J).val := k.isLt
    rw [ancestor_step k (hleg k) _ hk, ancestor_step k (hleg k) _ hk] at hxy
    rw [Fin.val_castSucc] at hi
    have h := ih k.succ (by rw [Fin.val_succ]; omega) _ _ hxy
    exact (CompactMinimumComparison.fine_dist_le (s.grid hs ref k) (hleg k) x y).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 4))

end Levels

end SigmaModel.CalRestrictedCoupling

module

public import SigmaModel.Statements.Cal.ForwardSteps
public import SigmaModel.Proofs.Ends.Weights.Compare
public import SigmaModel.Proofs.Stiff.ChainConditional

/-!
# Ancestors on the reference grids and counting near a window

One step of `Cal.ancestor` is the block index of the step; on the reference grids the ancestor is
the quotient of the coordinates by a power of `L`, so that a window of bounded diameter at a later
level has a bounded number of sites. The labels whose patches meet the neighbourhood of a window
are counted by their centres. Used for `CalRestrictedLipschitz` (P2:L4803–4813).
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.CalRestrictedLipschitz

theorem ancestor_self (s : Schedule) (ref : Bool) (i : Fin (s.J + 1))
    [NeZero (s.sideAt ref i)] (x : s.LevelSite ref i) : Cal.ancestor s ref i i x = x := by
  unfold Cal.ancestor
  simp

theorem ancestor_step (s : Schedule) (hs : s.Valid) (ref : Bool) (i : Fin s.J)
    (x : s.LevelSite ref i.castSucc) :
    Cal.ancestor s ref i.castSucc i.succ x = (s.grid hs ref i).index x := by
  unfold Cal.ancestor
  have h : (i.succ : Fin (s.J + 1)).val - (i.castSucc : Fin (s.J + 1)).val = 1 := by simp
  rw [h]
  rfl

private theorem sideAt_true (s : Schedule) (l : ℕ) :
    s.sideAt true l = referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J - l) := rfl

/-- The reference grids have no remainder. -/
private theorem remainder_true (s : Schedule) {l : ℕ} (hl : l < s.J) :
    s.sideAt true l - s.L * s.sideAt true (l + 1) = 0 := by
  rw [sideAt_true, sideAt_true]
  have h : s.J - l = s.J - (l + 1) + 1 := by omega
  rw [h, pow_succ]
  refine Nat.sub_eq_zero_of_le (le_of_eq ?_)
  ring

private theorem axisIndex_zero (L x : ℕ) : axisIndex L 0 x = x / L := by
  unfold axisIndex
  simp

private theorem foldl_ancestor (s : Schedule) (i : ℕ) (a : ℕ × ℕ) (N : ℕ) (hN : i + N ≤ s.J) :
    (List.range N).foldl (fun a k =>
      (axisIndex s.L (s.sideAt true (i + k) - s.L * s.sideAt true (i + k + 1)) a.1,
        axisIndex s.L (s.sideAt true (i + k) - s.L * s.sideAt true (i + k + 1)) a.2)) a =
      (a.1 / s.L ^ N, a.2 / s.L ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      remainder_true s (by omega : i + N < s.J)]
    simp only [axisIndex_zero, Nat.div_div_eq_div_mul, pow_succ]

private theorem ancestor_true (s : Schedule) (i j : Fin (s.J + 1)) (hij : i ≤ j)
    (x : s.LevelSite true i) :
    Cal.ancestor s true i j x =
      (((x.1.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j)),
        ((x.2.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j))) := by
  have h : i.val + (j.val - i.val) ≤ s.J := by
    have h1 : i.val ≤ j.val := hij
    have h2 := j.isLt
    omega
  unfold Cal.ancestor
  dsimp only
  rw [foldl_ancestor s i.val _ _ h]

/-- A set of sites of a reference grid is not much larger than its image at the last level. -/
theorem card_le_image_ancestor (s : Schedule) (hL : 0 < s.L) (i : Fin (s.J + 1))
    [NeZero (s.sideAt true i)] (A : Finset (s.LevelSite true i)) :
    A.card ≤ (A.image (Cal.ancestor s true i (Fin.last s.J))).card *
      (s.L ^ (s.J - i.val)) ^ 2 := by
  set N := s.J - i.val with hN
  have hLN : 0 < s.L ^ N := pow_pos hL _
  have hcast : ∀ a : ZMod (s.sideAt true i),
      (((a.val / s.L ^ N : ℕ) : ZMod (s.sideAt true (Fin.last s.J)))).val = a.val / s.L ^ N := by
    intro a
    refine ZMod.val_natCast_of_lt ?_
    have h1 : a.val < referenceTerminal s.mesh s.R s.J s.L * s.L ^ N := ZMod.val_lt a
    have h2 : referenceTerminal s.mesh s.R s.J s.L =
        s.sideAt true (Fin.last s.J : Fin (s.J + 1)) := by
      rw [sideAt_true, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    rw [mul_comm] at h1
    exact (Nat.div_lt_of_lt_mul h1).trans_le h2.le
  set f : s.LevelSite true i → s.LevelSite true (Fin.last s.J) × (ℕ × ℕ) := fun x =>
    (Cal.ancestor s true i (Fin.last s.J) x, (x.1.val % s.L ^ N, x.2.val % s.L ^ N)) with hf
  have hmap : ∀ x ∈ A, f x ∈ A.image (Cal.ancestor s true i (Fin.last s.J)) ×ˢ
      (Finset.range (s.L ^ N) ×ˢ Finset.range (s.L ^ N)) := by
    intro x hx
    simp only [hf, Finset.mem_product, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, Nat.mod_lt _ hLN, Nat.mod_lt _ hLN⟩
  have hinj : Set.InjOn f A := by
    intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have hle : i ≤ Fin.last s.J := Fin.le_last i
    rw [ancestor_true s i _ hle, ancestor_true s i _ hle] at h1
    obtain ⟨h5, h6⟩ := Prod.mk.inj h1
    have key : ∀ a b : ZMod (s.sideAt true i), a.val % s.L ^ N = b.val % s.L ^ N →
        ((a.val / s.L ^ N : ℕ) : ZMod (s.sideAt true (Fin.last s.J))) =
          ((b.val / s.L ^ N : ℕ) : ZMod (s.sideAt true (Fin.last s.J))) → a = b := by
      intro a b hm hd
      have hd' := congrArg ZMod.val hd
      rw [hcast, hcast] at hd'
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod a.val (s.L ^ N), ← Nat.div_add_mod b.val (s.L ^ N), hm, hd']
    exact Prod.ext (key _ _ h3 h5) (key _ _ h4 h6)
  refine (Finset.card_le_card_of_injOn f hmap hinj).trans_eq ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_range, sq]

section

variable {R : ℕ} [NeZero R]

theorem card_le_of_diameter (B : Finset (Site R R)) {diam : ℕ} (h : setDiameter B ≤ diam) :
    B.card ≤ (2 * diam + 1) ^ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  refine (Finset.card_le_card fun x hx => ?_).trans (CompactReplacementWeights.card_ball_le b diam)
  refine CompactReplacementWeights.mem_ball_of_dist (le_trans ?_ h)
  exact (Finset.le_sup (f := fun y => siteDist b y) hx).trans
    (Finset.le_sup (f := fun x => B.sup fun y => siteDist x y) hb)

theorem card_neighbourhood_le (A : Finset (Site R R)) (r : ℕ) :
    (neighbourhood A r).card ≤ A.card * (2 * r + 1) ^ 2 := by
  have h : neighbourhood A r ⊆ A.biUnion fun y => ball y r := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
    refine Finset.mem_biUnion.mpr ⟨y, hy, CompactReplacementWeights.mem_ball_of_dist ?_⟩
    rwa [Bg.PathGeometry.dist_comm]
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun y _ => CompactReplacementWeights.card_ball_le y r

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] {n ρ : ℕ} {d : StepData X Y (Site R R) J n}
  (hpatch : ∀ j, (d.rules j).patch ⊆ ball (d.rules j).centre ρ)
  {A : Finset (Site R R)} {radius : ℕ} {j : J} (hj : j ∈ Cal.selectNear d A radius)
include hpatch hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A selected label has its centre near the window. -/
theorem centre_mem_of_selectNear :
    (d.rules j).centre ∈ neighbourhood A (radius + 2 * ρ) := by
  unfold Cal.selectNear at hj
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
  obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hz2
  refine mem_nbhd.mpr ⟨y, hy, ?_⟩
  have h1 : siteDist (d.rules j).centre z ≤ 2 * ρ :=
    ChainConditional.siteDist_le_of_mem_ball (hpatch j hz1)
  have h2 := Bg.PathGeometry.dist_triangle (d.rules j).centre z y
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The patch of a selected label stays near the window. -/
theorem patch_subset_of_selectNear :
    (d.rules j).patch ⊆ neighbourhood A (radius + 4 * ρ) := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := mem_nbhd.mp (centre_mem_of_selectNear hpatch hj)
  refine mem_nbhd.mpr ⟨y, hy, ?_⟩
  have h1 : siteDist (d.rules j).centre x ≤ 2 * ρ :=
    ChainConditional.siteDist_le_of_mem_ball (hpatch j hx)
  rw [Bg.PathGeometry.dist_comm] at h1
  have h2 := Bg.PathGeometry.dist_triangle x (d.rules j).centre y
  omega

omit hj [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The selected labels are counted by their centres. -/
theorem card_selectNear_le {m : ℕ}
    (hm : ∀ x, (Finset.univ.filter fun j => (d.rules j).centre = x).card ≤ m) :
    (Cal.selectNear d A radius).card ≤ m * (neighbourhood A (radius + 2 * ρ)).card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun j => (d.rules j).centre)
    (fun j hj => centre_mem_of_selectNear hpatch hj) m fun x _ => ?_
  refine le_trans (Finset.card_le_card fun j hj => ?_) (hm x)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

end

end SigmaModel.CalRestrictedLipschitz

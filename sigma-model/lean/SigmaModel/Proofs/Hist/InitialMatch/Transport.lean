module

public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Proofs.Ends.Geometry
import SigmaModel.Proofs.Moves.FineMatch.Squares
import SigmaModel.Proofs.Moves.PenaltyJets.Bonds
import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# The test patches and prescribed passes of the first stage under a match (P2:L1493–1506, L1769)

For `HistoryInitialMatch.Stmt`. The labels of the first stage are the bonds, with test patch the
two ends, and the sites, with test patch the square of radius `rcut + 1` (P2:L1493–1506). A match
of radius `l` carries the patches which lie in the inner half to patches of the same kind, and
the prescribed passes agree on configurations which agree on the patch.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.HistoryInitialMatch

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-- `F` and `F'` lie in the inner halves of the match and correspond under it. -/
@[expose] def Carried {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
    (m : Match A A' l) (F : Finset (Site R R)) (F' : Finset (Site R' R')) : Prop :=
  F ⊆ neighbourhood A (l / 2) ∧ F' ⊆ neighbourhood A' (l / 2) ∧
    ∀ x : neighbourhood A l, x.val ∈ F ↔ (m.equiv x).val ∈ F'

/-- The correspondence of the labels of the first stage: same kind, corresponding test patches. -/
@[expose] def LabelRel (t : Tests) {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
    (m : Match A A' l) (j : InitialLabel R) (j' : InitialLabel R') : Prop :=
  Carried m (initialPatch t j) (initialPatch t j') ∧ j.isLeft = j'.isLeft

/-! ## Squares and bonds on one torus -/

/-- A coordinate square determines its centre when the period is at least four radii. -/
private theorem ball_inj {r : ℕ} (hr : 4 * r ≤ R) {x y : Site R R} (h : ball x r = ball y r) :
    x = y := by
  have hy : y ∈ ball x r := by
    rw [h]; exact CompactPass.ball_of_dist (by simp [siteDist])
  obtain ⟨v, hv1, hv2, hv⟩ := (FineMatch.mem_ball_iff_offs _ _ _).mp hy
  -- a corner of the second square on the far side of the first
  have key : ∀ w : ℤ × ℤ, w.1.natAbs ≤ r → w.2.natAbs ≤ r →
      (((v.1 + w.1 : ℤ) : ZMod R).valMinAbs).natAbs ≤ r ∧
        (((v.2 + w.2 : ℤ) : ZMod R).valMinAbs).natAbs ≤ r := by
    intro w hw1 hw2
    have hz : y + FineMatch.offs R w ∈ ball x r := by
      rw [h]; exact (FineMatch.mem_ball_iff_offs _ _ _).mpr ⟨w, hw1, hw2, rfl⟩
    rw [CompactPass.mem_ball_iff, siteMaxDist, max_le_iff] at hz
    have h1 : x.1 - (y + FineMatch.offs R w).1 = -((v.1 + w.1 : ℤ) : ZMod R) := by
      rw [hv]; simp only [FineMatch.offs, Prod.fst_add, Int.cast_add]; ring
    have h2 : x.2 - (y + FineMatch.offs R w).2 = -((v.2 + w.2 : ℤ) : ZMod R) := by
      rw [hv]; simp only [FineMatch.offs, Prod.snd_add, Int.cast_add]; ring
    rwa [h1, h2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg] at hz
  have zero : ∀ a : ℤ, a.natAbs ≤ r → ∃ c : ℤ, c.natAbs ≤ r ∧
      (((a + c : ℤ) : ZMod R).valMinAbs).natAbs ≤ r → a = 0 := by
    intro a ha
    refine ⟨if 0 ≤ a then r else -r, ?_⟩
    rintro ⟨h1, h2⟩
    have h3 : (a + if 0 ≤ a then (r : ℤ) else -r).natAbs = a.natAbs + r := by
      split <;> omega
    rw [FineMatch.natAbs_valMinAbs_intCast _ (by omega), h3] at h2
    omega
  obtain ⟨c1, hc1⟩ := zero v.1 hv1
  obtain ⟨c2, hc2⟩ := zero v.2 hv2
  have e1 : v.1 = 0 := by
    have hb : (if 0 ≤ v.1 then (r : ℤ) else -r).natAbs ≤ r := by split <;> omega
    have := (key (if 0 ≤ v.1 then (r : ℤ) else -r, 0) hb (by simp)).1
    rw [FineMatch.natAbs_valMinAbs_intCast _ (by split <;> omega)] at this
    split at this <;> omega
  have e2 : v.2 = 0 := by
    have hb : (if 0 ≤ v.2 then (r : ℤ) else -r).natAbs ≤ r := by split <;> omega
    have := (key (0, if 0 ≤ v.2 then (r : ℤ) else -r) (by simp) hb).2
    rw [FineMatch.natAbs_valMinAbs_intCast _ (by split <;> omega)] at this
    split at this <;> omega
  have hv0 : v = 0 := Prod.ext e1 e2
  rw [hv, hv0, FineMatch.offs_zero, add_zero]

omit [NeZero R] in
private theorem ends_of_joins {e : Bond R} {a b : Site R R} (h : Joins e a b) :
    ({e.1, e.tip} : Finset (Site R R)) = {a, b} := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.pair_comm]

omit [NeZero R] in
private theorem joins_of_mem {e : Bond R} {a b : Site R R}
    (ha : a ∈ ({e.1, e.tip} : Finset (Site R R)))
    (hb : b ∈ ({e.1, e.tip} : Finset (Site R R))) (h : a ≠ b) : Joins e a b := by
  rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (h rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (h rfl).elim

private theorem ends_ne (hR : 3 ≤ R) (e : Bond R) : e.1 ≠ e.tip := by
  intro h
  have h1 := siteDist_tip hR e
  rw [← h] at h1
  simp [siteDist] at h1

/-- A label of the first stage is determined by its kind and its test patch. -/
private theorem patch_inj (t : Tests) (hR : 3 ≤ R) (hr : 4 * (t.rcut + 1) ≤ R)
    {j k : InitialLabel R} (hk : j.isLeft = k.isLeft)
    (h : initialPatch t j = initialPatch t k) : j = k := by
  rcases j with e | x <;> rcases k with f | y <;> simp only [Sum.isLeft_inl,
    Sum.isLeft_inr, Bool.true_eq_false, Bool.false_eq_true] at hk
  · change ({e.1, e.tip} : Finset _) = {f.1, f.tip} at h
    have hf : Joins f e.1 e.tip := by
      refine joins_of_mem ?_ ?_ (ends_ne hR e) <;> rw [← h] <;> simp
    exact congrArg Sum.inl (joins_unique hR (Or.inl ⟨rfl, rfl⟩) hf)
  · exact congrArg Sum.inr (ball_inj hr h)

/-! ## Under a match -/

section Match

variable {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} (m : Match A A' l)

private theorem inner_le : neighbourhood A (l / 2) ⊆ neighbourhood A l :=
  nbhd_mono (Nat.div_le_self l 2)

private theorem half (x : neighbourhood A l) :
    x.val ∈ neighbourhood A (l / 2) ↔ (m.equiv x).val ∈ neighbourhood A' (l / 2) :=
  match_nbhd_iff m (Nat.div_le_self l 2) x

private theorem preimage {y : Site R' R'} (hy : y ∈ neighbourhood A' l) :
    ∃ x : neighbourhood A l, (m.equiv x).val = y :=
  ⟨m.equiv.symm ⟨y, hy⟩, by rw [Equiv.apply_symm_apply]⟩

/-- Sets which correspond under the match and of which one lies in the inner half. -/
private theorem carried_of {F : Finset (Site R R)} {F' : Finset (Site R' R')}
    (h1 : F ⊆ neighbourhood A l) (h2 : F' ⊆ neighbourhood A' l)
    (h : ∀ x : neighbourhood A l, x.val ∈ F ↔ (m.equiv x).val ∈ F')
    (hin : F ⊆ neighbourhood A (l / 2) ∨ F' ⊆ neighbourhood A' (l / 2)) :
    Carried m F F' := by
  rcases hin with hin | hin
  · refine ⟨hin, fun y hy => ?_, h⟩
    obtain ⟨x, rfl⟩ := preimage m (h2 hy)
    exact (half m x).mp (hin ((h x).mpr hy))
  · refine ⟨fun x hx => ?_, hin, h⟩
    exact (half m ⟨x, h1 hx⟩).mpr (hin ((h ⟨x, h1 hx⟩).mp hx))

/-- The source of a correspondence determines the target. -/
private theorem carried_right {F : Finset (Site R R)} {F' G' : Finset (Site R' R')}
    (h : Carried m F F') (h' : Carried m F G') : F' = G' := by
  ext y
  constructor <;> intro hy
  · obtain ⟨x, rfl⟩ := preimage m (inner_le (h.2.1 hy))
    exact (h'.2.2 x).mp ((h.2.2 x).mpr hy)
  · obtain ⟨x, rfl⟩ := preimage m (inner_le (h'.2.1 hy))
    exact (h.2.2 x).mp ((h'.2.2 x).mpr hy)

/-- The target of a correspondence determines the source. -/
private theorem carried_left {F G : Finset (Site R R)} {F' : Finset (Site R' R')}
    (h : Carried m F F') (h' : Carried m G F') : F = G := by
  ext x
  constructor <;> intro hx
  · exact (h'.2.2 ⟨x, inner_le (h.1 hx)⟩).mpr ((h.2.2 ⟨x, _⟩).mp hx)
  · exact (h.2.2 ⟨x, inner_le (h'.1 hx)⟩).mpr ((h'.2.2 ⟨x, _⟩).mp hx)

private theorem mem_ends_iff {e : Bond R} {e' : Bond R'} {a b : neighbourhood A l}
    (h : Joins e a.val b.val) (h' : Joins e' (m.equiv a).val (m.equiv b).val)
    (x : neighbourhood A l) :
    x.val ∈ ({e.1, e.tip} : Finset (Site R R)) ↔
      (m.equiv x).val ∈ ({e'.1, e'.tip} : Finset (Site R' R')) := by
  simp only [ends_of_joins h, ends_of_joins h', Finset.mem_insert, Finset.mem_singleton,
    Subtype.coe_inj, m.equiv.apply_eq_iff_eq]

/-- A bond near the changed set has an image. -/
private theorem bond_image (e : Bond R) (h1 : e.1 ∈ neighbourhood A l)
    (h2 : e.tip ∈ neighbourhood A l) {s : ℕ} (hs : e.1 ∈ neighbourhood A s) (hsl : s + 1 ≤ l) :
    ∃ e' : Bond R', Joins e' (m.equiv ⟨e.1, h1⟩).val (m.equiv ⟨e.tip, h2⟩).val :=
  FineMatch.match_bond m e h1 h2 hs hsl

/-- A bond in the target neighbourhood has a preimage. -/
private theorem bond_preimage (hR' : 3 ≤ R') (e' : Bond R') (h1 : e'.1 ∈ neighbourhood A' l)
    (h2 : e'.tip ∈ neighbourhood A' l) :
    ∃ (e : Bond R) (a b : neighbourhood A l),
      Joins e a.val b.val ∧ Joins e' (m.equiv a).val (m.equiv b).val := by
  obtain ⟨a, ha⟩ := preimage m h1
  obtain ⟨b, hb⟩ := preimage m h2
  have hd : siteDist a.val b.val = 1 := by
    rw [← m.adjacency a b, ha, hb]; exact siteDist_tip hR' e'
  obtain ⟨e, he⟩ := exists_joins hd
  exact ⟨e, a, b, he, Or.inl ⟨ha.symm, hb.symm⟩⟩

/-- Squares about matched centres of the inner half. -/
private theorem carried_ball {r : ℕ} (hr : l / 2 + 2 * r ≤ l) (x : neighbourhood A l)
    (hx : x.val ∈ neighbourhood A (l / 2))
    (hin : ball x.val r ⊆ neighbourhood A (l / 2) ∨
      ball (m.equiv x).val r ⊆ neighbourhood A' (l / 2)) :
    Carried m (ball x.val r) (ball (m.equiv x).val r) :=
  carried_of m (fun _ hz => FineMatch.mem_nbhd_of_mem_ball hx hz hr)
    (fun _ hz => FineMatch.mem_nbhd_of_mem_ball ((half m x).mp hx) hz hr)
    (fun z => FineMatch.match_mem_ball_iff m x z hx hr) hin

/-! ## The correspondence of the labels -/

variable (t : Tests)

theorem labelRel_exists (hl : l / 2 + 2 * (t.rcut + 1) ≤ l) (j : InitialLabel R)
    (hj : initialPatch t j ⊆ neighbourhood A (l / 2)) : ∃ j', LabelRel t m j j' := by
  rcases j with e | x
  · have h1 : e.1 ∈ neighbourhood A (l / 2) := hj (Finset.mem_insert_self _ _)
    have h2 : e.tip ∈ neighbourhood A (l / 2) :=
      hj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨e', he'⟩ := bond_image m e (inner_le h1) (inner_le h2) h1 (by omega)
    have hiff := mem_ends_iff m (e := e) (a := ⟨e.1, inner_le h1⟩) (b := ⟨e.tip, inner_le h2⟩)
      (Or.inl ⟨rfl, rfl⟩) he'
    refine ⟨.inl e', carried_of m (hj.trans inner_le) ?_ hiff (.inl hj), rfl⟩
    intro y hy
    change y ∈ ({e'.1, e'.tip} : Finset _) at hy
    rw [ends_of_joins he', Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> exact Subtype.property _
  · have hx : x ∈ neighbourhood A (l / 2) :=
      hj (CompactPass.ball_of_dist (by simp [siteDist]))
    exact ⟨.inr (m.equiv ⟨x, inner_le hx⟩).val,
      carried_ball m hl ⟨x, inner_le hx⟩ hx (.inl hj), rfl⟩

theorem labelRel_exists_symm (hR' : 3 ≤ R') (hl : l / 2 + 2 * (t.rcut + 1) ≤ l)
    (j' : InitialLabel R') (hj : initialPatch t j' ⊆ neighbourhood A' (l / 2)) :
    ∃ j, LabelRel t m j j' := by
  have hin' : neighbourhood A' (l / 2) ⊆ neighbourhood A' l := nbhd_mono (Nat.div_le_self l 2)
  rcases j' with e' | x'
  · obtain ⟨e, a, b, he, he'⟩ := bond_preimage m hR' e'
      (hin' (hj (Finset.mem_insert_self _ _)))
      (hin' (hj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    refine ⟨.inl e, carried_of m ?_ (hj.trans hin') (mem_ends_iff m he he') (.inr hj), rfl⟩
    intro y hy
    change y ∈ ({e.1, e.tip} : Finset _) at hy
    rw [ends_of_joins he, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> exact Subtype.property _
  · have hx' : x' ∈ neighbourhood A' (l / 2) :=
      hj (CompactPass.ball_of_dist (by simp [siteDist]))
    obtain ⟨x, rfl⟩ := preimage m (hin' hx')
    exact ⟨.inr x.val, carried_ball m hl x ((half m x).mpr hx') (.inr hj), rfl⟩

theorem labelRel_right_unique (hR' : 3 ≤ R') (hr : 4 * (t.rcut + 1) ≤ R')
    {j : InitialLabel R} {j' k' : InitialLabel R'} (h : LabelRel t m j j')
    (h' : LabelRel t m j k') : j' = k' :=
  patch_inj t hR' hr (h.2.symm.trans h'.2) (carried_right m h.1 h'.1)

theorem labelRel_left_unique (hR : 3 ≤ R) (hr : 4 * (t.rcut + 1) ≤ R)
    {j k : InitialLabel R} {j' : InitialLabel R'} (h : LabelRel t m j j')
    (h' : LabelRel t m k j') : j = k :=
  patch_inj t hR hr (h.2.trans h'.2.symm) (carried_left m h.1 h'.1)

/-! ## The prescribed passes -/

variable (q : Config (Site R R) n) (q' : Config (Site R' R') n)

omit [NeZero R] [NeZero R'] in
private theorem chord_joins {S : ℕ} (w : Config (Site S S) n) {e : Bond S} {a b : Site S S}
    (h : Joins e a b) : chord w e = ‖(w a : Amb n) - w b‖ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [chord, h1, h2]
  · rw [chord, h1, h2, norm_sub_rev]

omit [NeZero R] [NeZero R'] in
private theorem bondDistance_joins {S : ℕ} (x : Site S S) {e : Bond S} {a b : Site S S}
    (h : Joins e a b) : bondDistance x e = min (siteDist x a) (siteDist x b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [bondDistance, h1, h2]
  · rw [bondDistance, h1, h2, min_comm]

/-- Matched bonds with ends in the square have the same distance and chord. -/
private theorem bond_data {r : ℕ} (hr : l / 2 + 2 * r ≤ l) (x : neighbourhood A l)
    (hx : x.val ∈ neighbourhood A (l / 2))
    (hq : ∀ z : neighbourhood A l, z.val ∈ ball x.val r → q z.val = q' (m.equiv z).val)
    {e : Bond R} {e' : Bond R'} {a b : neighbourhood A l}
    (h : Joins e a.val b.val) (h' : Joins e' (m.equiv a).val (m.equiv b).val)
    (ha : a.val ∈ ball x.val r) (hb : b.val ∈ ball x.val r) :
    bondDistance (m.equiv x).val e' = bondDistance x.val e ∧ chord q' e' = chord q e := by
  have dist : ∀ z : neighbourhood A l, z.val ∈ ball x.val r →
      siteDist (m.equiv x).val (m.equiv z).val = siteDist x.val z.val := by
    intro z hz
    have hz' : siteDist x.val z.val ≤ 2 * r := by
      rw [CompactPass.mem_ball_iff, siteMaxDist, max_le_iff] at hz
      unfold siteDist
      omega
    rw [Bg.PathGeometry.dist_comm x.val] at hz' ⊢
    rw [Bg.PathGeometry.dist_comm (m.equiv x).val]
    exact FineMatch.match_siteDist m x z hx (by omega)
  constructor
  · rw [bondDistance_joins _ h', bondDistance_joins _ h, dist a ha, dist b hb]
  · rw [chord_joins q' h', chord_joins q h, hq a ha, hq b hb]

/-- The local energy of the incoming cutoff is carried by the match. -/
private theorem ezero_match (hR : 3 ≤ R) (hR' : 3 ≤ R') (hl : l / 2 + 2 * (t.rcut + 1) ≤ l)
    (x : neighbourhood A l) (hx : x.val ∈ neighbourhood A (l / 2))
    (hq : ∀ z : neighbourhood A l, z.val ∈ ball x.val (t.rcut + 1) →
      q z.val = q' (m.equiv z).val) :
    t.Ezero q x.val = t.Ezero q' (m.equiv x).val := by
  have ends : ∀ {S : ℕ} [NeZero S] (y : Site S S) (e : Bond S), bondDistance y e ≤ t.rcut →
      e.1 ∈ ball y (t.rcut + 1) ∧ e.tip ∈ ball y (t.rcut + 1) := by
    intro S _ y e he
    obtain ⟨h1, h2⟩ := CompactPass.dist_to_bond_ends he
    exact ⟨CompactPass.ball_of_dist h1, CompactPass.ball_of_dist h2⟩
  have image : ∀ e : Bond R, bondDistance x.val e ≤ t.rcut →
      ∃ (e' : Bond R') (a b : neighbourhood A l), a.val = e.1 ∧ b.val = e.tip ∧
        Joins e' (m.equiv a).val (m.equiv b).val ∧
        bondDistance (m.equiv x).val e' = bondDistance x.val e ∧ chord q' e' = chord q e := by
    intro e he
    obtain ⟨h1, h2⟩ := ends _ e he
    have n1 := FineMatch.mem_nbhd_of_mem_ball hx h1 hl
    have n2 := FineMatch.mem_nbhd_of_mem_ball hx h2 hl
    -- the base lies close enough to the changed set for the image of the bond
    have hd : siteDist e.1 x.val ≤ t.rcut + 1 := by
      rw [Bg.PathGeometry.dist_comm]; exact (CompactPass.dist_to_bond_ends he).1
    obtain ⟨e', he'⟩ := bond_image m e n1 n2 (nbhd_of_dist hx hd) (by omega)
    obtain ⟨c1, c2⟩ := bond_data m q q' hl x hx hq (e := e) (e' := e') (a := ⟨e.1, n1⟩)
      (b := ⟨e.tip, n2⟩) (Or.inl ⟨rfl, rfl⟩) he' h1 h2
    exact ⟨e', ⟨e.1, n1⟩, ⟨e.tip, n2⟩, rfl, rfl, he', c1, c2⟩
  unfold Tests.Ezero
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have mem : ∀ e, e ∈ Finset.univ.filter (fun e : Bond R => bondDistance x.val e ≤ t.rcut) →
      bondDistance x.val e ≤ t.rcut := fun e he => (Finset.mem_filter.mp he).2
  choose f a b ha hb hj hd hc using image
  refine Finset.sum_bij (fun e he => f e (mem e he)) ?_ ?_ ?_ ?_
  · intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hd]; exact mem e he
  · intro e1 h1 e2 h2 h
    have j1 := hj e1 (mem e1 h1)
    have j2 := hj e2 (mem e2 h2)
    rw [← h] at j2
    have c1 : Joins e1 (a e1 (mem e1 h1)).val (b e1 (mem e1 h1)).val :=
      Or.inl ⟨(ha _ _).symm, (hb _ _).symm⟩
    refine joins_unique hR c1 ?_
    have inj : ∀ u v : neighbourhood A l, (m.equiv u).val = (m.equiv v).val → u.val = v.val :=
      fun u v huv => congrArg Subtype.val (m.equiv.injective (Subtype.ext huv))
    rcases j1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases j2 with ⟨p3, p4⟩ | ⟨p3, p4⟩
    · rw [inj _ _ (p1.symm.trans p3), inj _ _ (p2.symm.trans p4), ha, hb]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [inj _ _ (p1.symm.trans p3), inj _ _ (p2.symm.trans p4), ha, hb]
      exact Or.inr ⟨rfl, rfl⟩
    · rw [inj _ _ (p2.symm.trans p4), inj _ _ (p1.symm.trans p3), ha, hb]
      exact Or.inr ⟨rfl, rfl⟩
    · rw [inj _ _ (p2.symm.trans p4), inj _ _ (p1.symm.trans p3), ha, hb]
      exact Or.inl ⟨rfl, rfl⟩
  · intro e' he'
    have hle : bondDistance (m.equiv x).val e' ≤ t.rcut := (Finset.mem_filter.mp he').2
    have hx' := (half m x).mp hx
    obtain ⟨h1, h2⟩ := ends _ e' hle
    obtain ⟨e, u, v, he, he''⟩ := bond_preimage m hR' e'
      (FineMatch.mem_nbhd_of_mem_ball hx' h1 hl) (FineMatch.mem_nbhd_of_mem_ball hx' h2 hl)
    have back : ∀ z : neighbourhood A l, (m.equiv z).val ∈ ({e'.1, e'.tip} : Finset _) →
        z.val ∈ ball x.val (t.rcut + 1) := by
      intro z hz
      refine (FineMatch.match_mem_ball_iff m x z hx hl).mpr ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz] <;> assumption
    have hu := back u (by rw [ends_of_joins he'']; simp)
    have hv := back v (by rw [ends_of_joins he'']; simp)
    have hbd := (bond_data m q q' hl x hx hq he he'' hu hv).1
    have heS : e ∈ Finset.univ.filter (fun e : Bond R => bondDistance x.val e ≤ t.rcut) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd ▸ hle⟩
    refine ⟨e, heS, ?_⟩
    have img := (mem_ends_iff m he he'' (a _ (mem e heS))).mp (by rw [ha]; simp)
    have img' := (mem_ends_iff m he he'' (b _ (mem e heS))).mp (by rw [hb]; simp)
    refine joins_unique hR' (hj e (mem e heS)) (joins_of_mem img img' ?_)
    intro hab
    have := congrArg Subtype.val (m.equiv.injective (Subtype.ext hab))
    rw [ha, hb] at this
    exact ends_ne hR e this
  · intro e he
    rw [hd, hc]

/-- The prescribed passes of related labels agree on configurations which agree on the patch. -/
theorem labelRel_pass (hR : 3 ≤ R) (hR' : 3 ≤ R') (hr : 4 * (t.rcut + 1) ≤ R')
    (hl : l / 2 + 2 * (t.rcut + 1) ≤ l) (b : ℝ) {j : InitialLabel R} {j' : InitialLabel R'}
    (h : LabelRel t m j j')
    (hq : ∀ z : neighbourhood A l, z.val ∈ initialPatch t j → q z.val = q' (m.equiv z).val) :
    t.initialPass b q j = t.initialPass b q' j' := by
  obtain ⟨hc, hk⟩ := h
  rcases j with e | x <;> rcases j' with e' | x' <;> simp only [Sum.isLeft_inl,
    Sum.isLeft_inr, Bool.true_eq_false, Bool.false_eq_true] at hk
  · change Carried m {e.1, e.tip} {e'.1, e'.tip} at hc
    change ∀ z : neighbourhood A l, z.val ∈ ({e.1, e.tip} : Finset _) → _ at hq
    let u : neighbourhood A l := ⟨e.1, inner_le (hc.1 (by simp))⟩
    let v : neighbourhood A l := ⟨e.tip, inner_le (hc.1 (by simp))⟩
    have hu : u.val ∈ ({e.1, e.tip} : Finset _) := by simp [u]
    have hv : v.val ∈ ({e.1, e.tip} : Finset _) := by simp [v]
    have hj : Joins e' (m.equiv u).val (m.equiv v).val := by
      refine joins_of_mem ((hc.2.2 u).mp hu) ((hc.2.2 v).mp hv) fun huv => ?_
      exact ends_ne hR e
        (congrArg Subtype.val (m.equiv.injective (Subtype.ext huv)) : u.val = v.val)
    have hch : chord q' e' = chord q e := by
      rw [chord_joins q' hj, ← hq u hu, ← hq v hv]
      rfl
    simp only [Tests.initialPass, hch]
  · change Carried m (ball x (t.rcut + 1)) (ball x' (t.rcut + 1)) at hc
    change ∀ z : neighbourhood A l, z.val ∈ ball x (t.rcut + 1) → _ at hq
    have hx : x ∈ neighbourhood A (l / 2) :=
      hc.1 (CompactPass.ball_of_dist (by simp [siteDist]))
    have hx' : x' = (m.equiv ⟨x, inner_le hx⟩).val :=
      ball_inj hr (carried_right m hc
        (carried_ball m hl ⟨x, inner_le hx⟩ hx (.inl hc.1)))
    have hE := ezero_match m t q q' hR hR' hl ⟨x, inner_le hx⟩ hx hq
    rw [← hx'] at hE
    simp only [Tests.initialPass, Tests.χ, hE]

end Match

end SigmaModel.HistoryInitialMatch

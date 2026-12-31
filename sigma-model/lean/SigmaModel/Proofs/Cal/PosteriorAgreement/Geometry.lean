module

public import SigmaModel.Proofs.Tilt.PathGain.Ancestors
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Ends.Geometry

/-!
# Windows on the reference grids
For `CalPosteriorAgreement`, P2:L4701–4704: on the reference grids an ancestor is the quotient of
the coordinates by a power of `L`, so a window at a finer level lies over a window at a coarser
level whose radius is divided by the side ratio, and descendant sets grow by the square of it.
-/

public section

namespace SigmaModel.CalPosteriorAgreement

open Compact Stiff Cal

variable {s : Schedule}

theorem sideAt_eq {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ s.J) :
    s.sideAt true k = s.L^(j-k) * s.sideAt true j := by
  simp only [Schedule.sideAt, ite_true, referenceSide]
  have h : s.J - k = (j - k) + (s.J - j) := by omega
  rw [h, pow_add]
  ring

theorem val_ancestor_coord (hs : s.Valid) {k j : Fin (s.J+1)} (hkj : k ≤ j)
    (a : ZMod (s.sideAt true k)) :
    ZMod.val (n := s.sideAt true j) ((a.val / s.L^(j.val-k.val) : ℕ) : ZMod (s.sideAt true j)) =
      a.val / s.L^(j.val-k.val) := by
  have := s.levelNeZero hs true k
  refine ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul ?_)
  have h : k.val ≤ j.val := hkj
  rw [← sideAt_eq h (by omega)]
  exact ZMod.val_lt a

theorem ancestor_comp (hs : s.Valid) {k j l : Fin (s.J+1)} (hkj : k ≤ j) (hjl : j ≤ l)
    (x : s.LevelSite true k) :
    Cal.ancestor s true j l (Cal.ancestor s true k j x) = Cal.ancestor s true k l x := by
  have h1 : k.val ≤ j.val := hkj
  have h2 : j.val ≤ l.val := hjl
  have h : s.L^(j.val-k.val) * s.L^(l.val-j.val) = s.L^(l.val-k.val) := by
    rw [← pow_add]; congr 1; omega
  rw [TiltPathGain.ancestor_reference s k j hkj x,
    TiltPathGain.ancestor_reference s j l hjl,
    TiltPathGain.ancestor_reference s k l (hkj.trans hjl)]
  simp only [val_ancestor_coord hs hkj, Nat.div_div_eq_div_mul, h]

theorem mem_descendants (hs : s.Valid) {k i : Fin (s.J+1)}
    {A : Finset (s.LevelSite true i)} {x : s.LevelSite true k} :
    x ∈ descendants s hs true k i A ↔ Cal.ancestor s true k i x ∈ A := by
  simp [descendants]

theorem ancestor_mem_descendants (hs : s.Valid) {k j i : Fin (s.J+1)} (hkj : k ≤ j) (hji : j ≤ i)
    {A : Finset (s.LevelSite true i)} {x : s.LevelSite true k}
    (hx : x ∈ descendants s hs true k i A) :
    Cal.ancestor s true k j x ∈ descendants s hs true j i A := by
  rw [mem_descendants] at hx ⊢
  rwa [ancestor_comp hs hkj hji]

theorem descendants_self (hs : s.Valid) (i : Fin (s.J+1)) (A : Finset (s.LevelSite true i)) :
    descendants s hs true i i A = A := by
  have := s.levelNeZero hs true i
  ext x
  rw [mem_descendants, CalRestrictedLipschitz.ancestor_self s true i x]

theorem descendants_nonempty (hs : s.Valid) {k i : Fin (s.J+1)} (hki : k ≤ i)
    {A : Finset (s.LevelSite true i)} (hA : A.Nonempty) :
    (descendants s hs true k i A).Nonempty := by
  have := s.levelNeZero hs true i
  have := s.levelNeZero hs true k
  obtain ⟨y, hy⟩ := hA
  have h1 : k.val ≤ i.val := hki
  have hd : 0 < s.L^(i.val-k.val) := pow_pos (by have := hs.2.1; omega) _
  have hside : s.sideAt true k = s.L^(i.val-k.val) * s.sideAt true i := sideAt_eq h1 (by omega)
  have coord : ∀ a : ZMod (s.sideAt true i),
      (((ZMod.val (n := s.sideAt true k)
        ((s.L^(i.val-k.val) * a.val : ℕ) : ZMod (s.sideAt true k))) /
          s.L^(i.val-k.val) : ℕ) : ZMod (s.sideAt true i)) = a := by
    intro a
    have hlt : s.L^(i.val-k.val) * a.val < s.sideAt true k := by
      rw [hside]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hd
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hd, ZMod.natCast_zmod_val]
  refine ⟨(((s.L^(i.val-k.val) * y.1.val : ℕ) : ZMod (s.sideAt true k)),
    ((s.L^(i.val-k.val) * y.2.val : ℕ) : ZMod (s.sideAt true k))), ?_⟩
  rw [mem_descendants, TiltPathGain.ancestor_reference s k i hki]
  simp only [coord]
  exact hy

/-- A window of sites has at most the square of the side ratio as many descendants. -/
theorem card_descendants_le (hs : s.Valid) {k i : Fin (s.J+1)} (hki : k ≤ i)
    (A : Finset (s.LevelSite true i)) :
    (descendants s hs true k i A).card ≤ A.card * (s.L^(i.val-k.val))^2 := by
  have := s.levelNeZero hs true k
  have hd : 0 < s.L^(i.val-k.val) := pow_pos (by have := hs.2.1; omega) _
  set d := s.L^(i.val-k.val) with hdd
  set f : s.LevelSite true k → s.LevelSite true i × (ℕ × ℕ) := fun x =>
    (Cal.ancestor s true k i x, (x.1.val % d, x.2.val % d)) with hf
  have hmap : ∀ x ∈ descendants s hs true k i A,
      f x ∈ A ×ˢ (Finset.range d ×ˢ Finset.range d) := by
    intro x hx
    simp only [hf, Finset.mem_product, Finset.mem_range]
    exact ⟨(mem_descendants hs).mp hx, Nat.mod_lt _ hd, Nat.mod_lt _ hd⟩
  have hinj : Set.InjOn f (descendants s hs true k i A) := by
    intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    rw [TiltPathGain.ancestor_reference s k i hki, TiltPathGain.ancestor_reference s k i hki] at h1
    obtain ⟨h5, h6⟩ := Prod.mk.inj h1
    have key : ∀ a b : ZMod (s.sideAt true k), a.val % d = b.val % d →
        ((a.val / d : ℕ) : ZMod (s.sideAt true i)) =
          ((b.val / d : ℕ) : ZMod (s.sideAt true i)) → a = b := by
      intro a b hm hq
      have hq' := congrArg (ZMod.val (n := s.sideAt true i)) hq
      rw [val_ancestor_coord hs hki, val_ancestor_coord hs hki, ← hdd] at hq'
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod a.val d, ← Nat.div_add_mod b.val d, hm, hq']
    exact Prod.ext (key _ _ h3 h5) (key _ _ h4 h6)
  refine (Finset.card_le_card_of_injOn f hmap hinj).trans_eq ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_range, sq]

/-- The quotient by `d` of two residues modulo `d*R` moves them at most `δ/d+1` apart. -/
theorem natAbs_quotient_sub_le {R d f : ℕ} [NeZero f] [NeZero R] (hside : f = d * R)
    (hd : 0 < d) (a b : ZMod f) :
    (((a.val / d : ℕ) : ZMod R) - ((b.val / d : ℕ) : ZMod R)).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs / d + 1 := by
  set e : ℤ := (a - b).valMinAbs with he
  set off : ℤ := (b.val % d : ℕ) + e with hoff
  have hR : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hnat : ((d : ℤ) * (b.val / d : ℕ) + off) = (b.val : ℤ) + e := by
    have h := Nat.div_add_mod b.val d
    have h' : (d : ℤ) * (b.val / d : ℕ) + (b.val % d : ℕ) = (b.val : ℤ) := by exact_mod_cast h
    rw [hoff]; linarith
  have ha : (((d : ℤ) * (b.val / d : ℕ) + off : ℤ) : ZMod f) = a := by
    rw [hnat, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, he, ZMod.coe_valMinAbs]
    ring
  have h := TiltPathGain.quotient_intCast hside hR hd ((b.val / d : ℕ) : ℤ) off
  rw [ha] at h
  have hsub : ((a.val / d : ℕ) : ZMod R) - ((b.val / d : ℕ) : ZMod R) =
      ((off / d : ℤ) : ZMod R) := by
    rw [h, Int.cast_add, Int.cast_natCast]
    ring
  rw [hsub]
  refine (ZMod.natAbs_min_of_le_div_two R _ (off / d) (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)).trans ?_
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℤ) ≤ (b.val % d : ℕ) := by positivity
  have hm1 : ((b.val % d : ℕ) : ℤ) < d := by exact_mod_cast Nat.mod_lt _ hd
  have hq : ((e.natAbs / d : ℕ) : ℤ) = (e.natAbs : ℤ) / d := Int.natCast_ediv _ _
  have hr0 := Int.emod_nonneg (e.natAbs : ℤ) hd'.ne'
  have hr1 := Int.emod_lt_of_pos (e.natAbs : ℤ) hd'
  have hdm := Int.emod_add_mul_ediv (e.natAbs : ℤ) d
  have hup : off / d < (e.natAbs : ℤ) / d + 2 := by
    refine Int.ediv_lt_of_lt_mul hd' ?_
    have : e ≤ (e.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  have hlo : -((e.natAbs : ℤ) / d + 1) ≤ off / d := by
    refine Int.le_ediv_of_mul_le hd' ?_
    have : -(e.natAbs : ℤ) ≤ e := by omega
    nlinarith
  omega

theorem siteDist_ancestor_le (hs : s.Valid) {k j : Fin (s.J+1)} (hkj : k ≤ j)
    (x y : s.LevelSite true k) :
    siteDist (Cal.ancestor s true k j x) (Cal.ancestor s true k j y) ≤
      siteDist x y / s.L^(j.val-k.val) + 2 := by
  have := s.levelNeZero hs true k
  have := s.levelNeZero hs true j
  have h1 : k.val ≤ j.val := hkj
  have hd : 0 < s.L^(j.val-k.val) := pow_pos (by have := hs.2.1; omega) _
  have hside : s.sideAt true k = s.L^(j.val-k.val) * s.sideAt true j := sideAt_eq h1 (by omega)
  rw [TiltPathGain.ancestor_reference s k j hkj, TiltPathGain.ancestor_reference s k j hkj]
  have ha := natAbs_quotient_sub_le hside hd x.1 y.1
  have hb := natAbs_quotient_sub_le hside hd x.2 y.2
  have hsum : (x.1 - y.1).valMinAbs.natAbs / s.L^(j.val-k.val) +
      (x.2 - y.2).valMinAbs.natAbs / s.L^(j.val-k.val) ≤
        ((x.1 - y.1).valMinAbs.natAbs + (x.2 - y.2).valMinAbs.natAbs) / s.L^(j.val-k.val) :=
    Nat.div_add_div_le_add_div
  change (_ : ℕ) + _ ≤ siteDist x y / _ + 2
  unfold siteDist
  dsimp only
  omega

/-- The sites within `w` of the descendants at level `k` of the window `A`. -/
@[expose] noncomputable def window (hs : s.Valid) (i k : Fin (s.J+1))
    (A : Finset (s.LevelSite true i)) (w : ℕ) : Finset (s.LevelSite true k) :=
  letI := s.levelNeZero hs true k
  Compact.neighbourhood (descendants s hs true k i A) w

theorem mem_window (hs : s.Valid) {i k : Fin (s.J+1)} {A : Finset (s.LevelSite true i)} {w : ℕ}
    {x : s.LevelSite true k} :
    x ∈ window hs i k A w ↔ ∃ y ∈ descendants s hs true k i A, siteDist x y ≤ w := by
  have := s.levelNeZero hs true k
  exact mem_nbhd

theorem mem_window_of_mem (hs : s.Valid) {i k : Fin (s.J+1)}
    {A : Finset (s.LevelSite true i)} {y : s.LevelSite true k}
    (hy : y ∈ descendants s hs true k i A) (w : ℕ) : y ∈ window hs i k A w := by
  refine (mem_window hs).mpr ⟨y, hy, ?_⟩
  rw [(Bg.PathGeometry.dist_zero_iff y y).mpr rfl]
  exact Nat.zero_le _

theorem window_self (hs : s.Valid) (i : Fin (s.J+1)) (A : Finset (s.LevelSite true i)) (w : ℕ)
    [NeZero (s.sideAt true i)] : window hs i i A w = Compact.neighbourhood A w := by
  unfold window
  rw [descendants_self]

theorem window_nonempty (hs : s.Valid) {i k : Fin (s.J+1)} (hki : k ≤ i)
    {A : Finset (s.LevelSite true i)} (hA : A.Nonempty) (w : ℕ) :
    (window hs i k A w).Nonempty := by
  obtain ⟨y, hy⟩ := descendants_nonempty hs hki hA
  exact ⟨y, mem_window_of_mem hs hy w⟩

theorem card_window_le (hs : s.Valid) {i k : Fin (s.J+1)} (hki : k ≤ i)
    (A : Finset (s.LevelSite true i)) (w : ℕ) :
    (window hs i k A w).card ≤ A.card * (s.L^(i.val-k.val))^2 * (2*w+1)^2 := by
  have := s.levelNeZero hs true k
  exact (CalRestrictedLipschitz.card_neighbourhood_le _ w).trans
    (Nat.mul_le_mul_right _ (card_descendants_le hs hki A))

/-- Enlarging a window adds the radii. -/
theorem neighbourhood_window_subset (hs : s.Valid) (i k : Fin (s.J+1))
    (A : Finset (s.LevelSite true i)) (w ρ : ℕ) [NeZero (s.sideAt true k)] :
    Compact.neighbourhood (window hs i k A w) ρ ⊆ window hs i k A (w+ρ) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_nbhd.mp hx
  obtain ⟨z, hz, hyz⟩ := (mem_window hs).mp hy
  refine (mem_window hs).mpr ⟨z, hz, ?_⟩
  have := Bg.PathGeometry.dist_triangle x y z
  omega

/-- A window lies over a window at a coarser level. -/
theorem window_subset_descendants (hs : s.Valid) {i k j : Fin (s.J+1)} (hkj : k ≤ j)
    (hji : j ≤ i) (A : Finset (s.LevelSite true i)) (w : ℕ) :
    window hs i k A w ⊆
      descendants s hs true k j (window hs i j A (w / s.L^(j.val-k.val) + 2)) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (mem_window hs).mp hx
  refine (mem_descendants hs).mpr ((mem_window hs).mpr
    ⟨_, ancestor_mem_descendants hs hkj hji hy, ?_⟩)
  exact (siteDist_ancestor_le hs hkj x y).trans
    (Nat.add_le_add_right (Nat.div_le_div_right hxy) 2)

end SigmaModel.CalPosteriorAgreement

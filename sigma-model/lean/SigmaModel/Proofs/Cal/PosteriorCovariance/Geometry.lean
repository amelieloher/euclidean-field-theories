module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Parents, distances and cardinalities on the reference grids
For `CalPosteriorCovariance`, P2:L4701–4706. On the reference side every change of level is the
division of the coordinates by `L`. Distances of parents and numbers of descendants follow.
-/

public section

namespace SigmaModel.CalPosteriorCovariance

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid}

/-- The distance of two residues is at most the absolute value of any integer representing their
difference. -/
theorem natAbs_valMinAbs_intCast_le (M : ℕ) [NeZero M] (t : ℤ) :
    (t : ZMod M).valMinAbs.natAbs ≤ t.natAbs :=
  ZMod.natAbs_min_of_le_div_two M _ t (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem natAbs_ediv_sub_ediv_le (b d K : ℤ) (hK : 0 < K) :
    ((b + d) / K - b / K).natAbs ≤ d.natAbs / K.natAbs + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k := ⟨K.toNat, by omega⟩
  have h1 := Int.mul_ediv_add_emod (b + d) k
  have h2 := Int.mul_ediv_add_emod b k
  have h3 := Int.emod_nonneg (b + d) hK.ne'
  have h4 := Int.emod_nonneg b hK.ne'
  have h5 := Int.emod_lt_of_pos (b + d) hK
  have h6 := Int.emod_lt_of_pos b hK
  have h7 := Nat.div_add_mod d.natAbs k
  have h8 := Nat.mod_lt d.natAbs (show 0 < k by omega)
  have h7' : (k : ℤ) * ((d.natAbs / k : ℕ) : ℤ) + ((d.natAbs % k : ℕ) : ℤ) = (d.natAbs : ℤ) := by
    exact_mod_cast h7
  have h8' : ((d.natAbs % k : ℕ) : ℤ) < k := by exact_mod_cast h8
  have h9 : (0 : ℤ) ≤ ((d.natAbs % k : ℕ) : ℤ) := by positivity
  have hd : d ≤ (d.natAbs : ℤ) ∧ -d ≤ (d.natAbs : ℤ) := by omega
  have hu : (b + d) / (k : ℤ) - b / k < ((d.natAbs / k : ℕ) : ℤ) + 2 :=
    lt_of_mul_lt_mul_left (by linarith [hd.1]) hK.le
  have hl : -(((d.natAbs / k : ℕ) : ℤ) + 2) < (b + d) / (k : ℤ) - b / k :=
    lt_of_mul_lt_mul_left (by linarith [hd.2]) hK.le
  rw [Int.natAbs_natCast]
  generalize d.natAbs / k = e at hu hl ⊢
  omega

/-- One coordinate: division by `K` contracts the distance of residues up to one. -/
theorem dist_div_le {N M K : ℕ} (h : N = M * K) [NeZero N] [NeZero M] (hK : 0 < K)
    (a b : ZMod N) :
    (((a.val / K : ℕ) : ZMod M) - ((b.val / K : ℕ) : ZMod M)).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs / K + 1 := by
  subst h
  set d := (a - b).valMinAbs with hd
  have hcast : ((a.val : ℤ) : ZMod (M * K)) = (((b.val : ℤ) + d : ℤ) : ZMod (M * K)) := by
    rw [hd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm
  have ha : (a.val : ℤ) = (b.val : ℤ) + d + (K : ℤ) * ((M : ℤ) * k) := by
    push_cast at hk ⊢
    linarith
  have hq : (a.val : ℤ) / K = ((b.val : ℤ) + d) / K + (M : ℤ) * k := by
    rw [ha, Int.add_mul_ediv_left _ _ (by omega)]
  have e : (((a.val / K : ℕ) : ZMod M) - ((b.val / K : ℕ) : ZMod M)) =
      ((((b.val : ℤ) + d) / K - (b.val : ℤ) / K : ℤ) : ZMod M) := by
    have h1 : ((a.val / K : ℕ) : ZMod M) = (((a.val : ℤ) / K : ℤ) : ZMod M) := by
      rw [← Int.natCast_ediv, Int.cast_natCast]
    have h2 : ((b.val / K : ℕ) : ZMod M) = (((b.val : ℤ) / K : ℤ) : ZMod M) := by
      rw [← Int.natCast_ediv, Int.cast_natCast]
    rw [h1, h2, hq]
    push_cast
    rw [ZMod.natCast_self]
    ring
  rw [e]
  refine (natAbs_valMinAbs_intCast_le M _).trans ?_
  simpa using natAbs_ediv_sub_ediv_le (b.val : ℤ) d K (by omega)

/-- The reference sides grow by the factor `L` at each level towards the fine end. -/
theorem side_eq (s : Schedule) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.J) :
    s.sideAt true i = s.sideAt true j * s.L ^ (j - i) := by
  simp only [Schedule.sideAt, ite_true, referenceSide]
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

/-- On the reference side a parent is obtained by dividing the coordinates. -/
theorem ancestor_eq {i j : Fin (s.J+1)} (hij : i ≤ j) (x : s.LevelSite true i) :
    Cal.ancestor s true i j x =
      (((x.1.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j)),
        ((x.2.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j))) := by
  have hfold : ∀ n ≤ j.val - i.val, ∀ a : ℕ × ℕ,
      (List.range n).foldl (fun a k =>
        let l := i.val+k
        let r := s.sideAt true l - s.L*s.sideAt true (l+1)
        (axisIndex s.L r a.1, axisIndex s.L r a.2)) a = (a.1 / s.L ^ n, a.2 / s.L ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn a
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      have hr : s.sideAt true (i.val+n) - s.L * s.sideAt true (i.val+n+1) = 0 := by
        have hj := j.isLt
        have h := side_eq s (Nat.le_succ (i.val+n)) (show i.val+n+1 ≤ s.J by omega)
        rw [Nat.succ_eq_add_one, show i.val+n+1 - (i.val+n) = 1 by omega, pow_one] at h
        rw [h, mul_comm, Nat.sub_self]
      simp [hr, axisIndex, pow_succ, Nat.div_div_eq_div_mul]
  unfold Cal.ancestor
  rw [hfold _ le_rfl]

private theorem val_div_lt (hs : s.Valid) {i j : Fin (s.J+1)} (hij : i ≤ j)
    (a : ZMod (s.sideAt true i)) :
    a.val / s.L ^ (j.val - i.val) < s.sideAt true j := by
  have := s.levelNeZero hs true i
  have hL : 0 < s.L := by have := hs.2.1; omega
  rw [Nat.div_lt_iff_lt_mul (pow_pos hL _), ← side_eq s hij (by omega)]
  exact ZMod.val_lt a

private theorem val_ancestor (hs : s.Valid) {i j : Fin (s.J+1)} (hij : i ≤ j)
    (x : s.LevelSite true i) :
    (Cal.ancestor s true i j x).1.val = x.1.val / s.L ^ (j.val - i.val) ∧
      (Cal.ancestor s true i j x).2.val = x.2.val / s.L ^ (j.val - i.val) := by
  rw [ancestor_eq hij]
  exact ⟨ZMod.val_natCast_of_lt (val_div_lt hs hij x.1),
    ZMod.val_natCast_of_lt (val_div_lt hs hij x.2)⟩

theorem ancestor_refl (hs : s.Valid) (i : Fin (s.J+1)) (x : s.LevelSite true i) :
    Cal.ancestor s true i i x = x := by
  have := s.levelNeZero hs true i
  rw [ancestor_eq le_rfl]
  simp

theorem ancestor_comp (hs : s.Valid) {i j k : Fin (s.J+1)} (hij : i ≤ j) (hjk : j ≤ k)
    (x : s.LevelSite true i) :
    Cal.ancestor s true j k (Cal.ancestor s true i j x) = Cal.ancestor s true i k x := by
  have h := val_ancestor hs hij x
  have e : s.L ^ (j.val - i.val) * s.L ^ (k.val - j.val) = s.L ^ (k.val - i.val) := by
    rw [← pow_add]
    congr 1
    have : i.val ≤ j.val := hij
    have : j.val ≤ k.val := hjk
    omega
  rw [ancestor_eq hjk, ancestor_eq (hij.trans hjk), h.1, h.2, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, e]

/-- Parents are closer by the scale factor, up to the rounding in the two coordinates. -/
theorem dist_ancestor_le (hs : s.Valid) {i j : Fin (s.J+1)} (hij : i ≤ j)
    (x y : s.LevelSite true i) :
    siteDist (Cal.ancestor s true i j x) (Cal.ancestor s true i j y) ≤
      siteDist x y / s.L ^ (j.val - i.val) + 2 := by
  have := s.levelNeZero hs true i
  have := s.levelNeZero hs true j
  have hL : 0 < s.L := by have := hs.2.1; omega
  have h := side_eq s hij (show j.val ≤ s.J by omega)
  have h1 := dist_div_le h (pow_pos hL _) x.1 y.1
  have h2 := dist_div_le h (pow_pos hL _) x.2 y.2
  rw [ancestor_eq hij, ancestor_eq hij]
  unfold siteDist
  have h3 : (x.1 - y.1).valMinAbs.natAbs / s.L ^ (j.val - i.val) +
      (x.2 - y.2).valMinAbs.natAbs / s.L ^ (j.val - i.val) ≤
      ((x.1 - y.1).valMinAbs.natAbs + (x.2 - y.2).valMinAbs.natAbs) / s.L ^ (j.val - i.val) :=
    Nat.div_add_div_le_add_div
  dsimp only
  omega

theorem mem_descendants {i j : Fin (s.J+1)} {X : Finset (s.LevelSite true j)}
    {x : s.LevelSite true i} :
    x ∈ descendants s hs true i j X ↔ Cal.ancestor s true i j x ∈ X := by
  simp [descendants]

theorem descendants_self (i : Fin (s.J+1)) (X : Finset (s.LevelSite true i)) :
    descendants s hs true i i X = X := by
  ext x
  rw [mem_descendants, ancestor_refl hs]

theorem descendants_nonempty {i j : Fin (s.J+1)} (hij : i ≤ j)
    {X : Finset (s.LevelSite true j)} (hX : X.Nonempty) :
    (descendants s hs true i j X).Nonempty := by
  have := s.levelNeZero hs true j
  obtain ⟨y, hy⟩ := hX
  have hL : 0 < s.L := by have := hs.2.1; omega
  have h := side_eq s hij (show j.val ≤ s.J by omega)
  set K := s.L ^ (j.val - i.val) with hK
  have hK0 : 0 < K := pow_pos hL _
  have lt : ∀ a : ZMod (s.sideAt true j), a.val * K < s.sideAt true i := fun a => by
    rw [h]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt a) hK0
  refine ⟨(((y.1.val * K : ℕ) : ZMod (s.sideAt true i)),
    ((y.2.val * K : ℕ) : ZMod (s.sideAt true i))), mem_descendants.mpr ?_⟩
  rw [ancestor_eq hij]
  dsimp only
  rw [ZMod.val_natCast_of_lt (lt y.1), ZMod.val_natCast_of_lt (lt y.2), ← hK,
    Nat.mul_div_cancel _ hK0, Nat.mul_div_cancel _ hK0]
  simpa [ZMod.natCast_zmod_val] using hy

/-- A site has at most `L^(2d)` descendants `d` levels below. -/
theorem card_descendants_le {i j : Fin (s.J+1)} (hij : i ≤ j)
    (X : Finset (s.LevelSite true j)) :
    (descendants s hs true i j X).card ≤ X.card * s.L ^ (2 * (j.val - i.val)) := by
  have := s.levelNeZero hs true i
  have hL : 0 < s.L := by have := hs.2.1; omega
  set K := s.L ^ (j.val - i.val) with hK
  have hK0 : 0 < K := pow_pos hL _
  have e : s.L ^ (2 * (j.val - i.val)) = K * K := by rw [hK, ← pow_add, two_mul]
  have hc : (X ×ˢ (Finset.range K ×ˢ Finset.range K)).card = X.card * (K * K) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_range]
  rw [e, ← hc]
  refine Finset.card_le_card_of_injOn
    (fun x => (Cal.ancestor s true i j x, (x.1.val % K, x.2.val % K))) (fun x hx => ?_)
    (fun x _ y _ hxy => ?_)
  · have hx' := mem_descendants.mp (Finset.mem_coe.mp hx)
    simp [hx', Nat.mod_lt _ hK0]
  · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hxy
    obtain ⟨h3, h4⟩ := Prod.mk.injEq .. ▸ h2
    have vx := val_ancestor hs hij x
    have vy := val_ancestor hs hij y
    rw [h1] at vx
    have q1 : x.1.val / K = y.1.val / K := vx.1.symm.trans vy.1
    have q2 : x.2.val / K = y.2.val / K := vx.2.symm.trans vy.2
    refine Prod.ext (ZMod.val_injective _ ?_) (ZMod.val_injective _ ?_)
    · rw [← Nat.div_add_mod x.1.val K, ← Nat.div_add_mod y.1.val K, q1, h3]
    · rw [← Nat.div_add_mod x.2.val K, ← Nat.div_add_mod y.2.val K, q2, h4]

theorem mem_neighbourhood {R : ℕ} [NeZero R] {X : Finset (Site R R)} {r : ℕ} {x : Site R R} :
    x ∈ Compact.neighbourhood X r ↔ ∃ y ∈ X, siteDist x y ≤ r := by
  simp [Compact.neighbourhood]

theorem subset_neighbourhood {R : ℕ} [NeZero R] (X : Finset (Site R R)) (r : ℕ) :
    X ⊆ Compact.neighbourhood X r := fun x hx =>
  mem_neighbourhood.mpr ⟨x, hx, by simp [siteDist]⟩

/-- A neighbourhood of radius `r` has at most `(2r+1)²` sites for each centre. -/
theorem card_neighbourhood_le {R : ℕ} [NeZero R] (X : Finset (Site R R)) (r : ℕ) :
    (Compact.neighbourhood X r).card ≤ X.card * (2 * r + 1) ^ 2 := by
  set I := Finset.Icc (-(r : ℤ)) r with hI
  have hsub : Compact.neighbourhood X r ⊆ X.biUnion fun y =>
      (I ×ˢ I).image fun a => ((y.1 + a.1, y.2 + a.2) : Site R R) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_neighbourhood.mp hx
    unfold siteDist at hxy
    refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr
      ⟨((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs), ?_, ?_⟩⟩
    · rw [Finset.mem_product, hI, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · simp [ZMod.coe_valMinAbs]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, hI, Int.card_Icc, sq]
  congr 1 <;> omega

/-- The parents of a neighbourhood of descendants lie in a smaller neighbourhood of the
descendants at the parent level. -/
theorem image_ancestor_subset {m k i : Fin (s.J+1)} (hmk : m ≤ k) (hki : k ≤ i)
    (X : Finset (s.LevelSite true i)) (R : ℕ) :
    letI := s.levelNeZero hs true m
    letI := s.levelNeZero hs true k
    (Compact.neighbourhood (descendants s hs true m i X) R).image (Cal.ancestor s true m k) ⊆
      Compact.neighbourhood (descendants s hs true k i X) (R / s.L ^ (k.val - m.val) + 2) := by
  have := s.levelNeZero hs true m
  have := s.levelNeZero hs true k
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, ha, hxa⟩ := mem_neighbourhood.mp hx
  refine mem_neighbourhood.mpr ⟨Cal.ancestor s true m k a, mem_descendants.mpr ?_, ?_⟩
  · rw [ancestor_comp hs hmk hki]
    exact mem_descendants.mp ha
  · exact (dist_ancestor_le hs hmk x a).trans
      (Nat.add_le_add_right (Nat.div_le_div_right hxa) 2)

/-- A neighbourhood of descendants consists of descendants of a neighbourhood. -/
theorem neighbourhood_subset_descendants {k i : Fin (s.J+1)} (hki : k ≤ i)
    (X : Finset (s.LevelSite true i)) (R : ℕ) :
    letI := s.levelNeZero hs true k
    letI := s.levelNeZero hs true i
    Compact.neighbourhood (descendants s hs true k i X) R ⊆
      descendants s hs true k i
        (Compact.neighbourhood X (R / s.L ^ (i.val - k.val) + 2)) := by
  have := s.levelNeZero hs true k
  have := s.levelNeZero hs true i
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_neighbourhood.mp hx
  refine mem_descendants.mpr (mem_neighbourhood.mpr
    ⟨Cal.ancestor s true k i a, mem_descendants.mp ha, ?_⟩)
  exact (dist_ancestor_le hs hki x a).trans (Nat.add_le_add_right (Nat.div_le_div_right hxa) 2)

theorem card_neighbourhood_descendants_le {k i : Fin (s.J+1)} (hki : k ≤ i)
    (X : Finset (s.LevelSite true i)) (R : ℕ) :
    letI := s.levelNeZero hs true k
    (Compact.neighbourhood (descendants s hs true k i X) R).card ≤
      X.card * (2 * (R / s.L ^ (i.val - k.val) + 2) + 1) ^ 2 * s.L ^ (2 * (i.val - k.val)) := by
  have := s.levelNeZero hs true k
  have := s.levelNeZero hs true i
  refine (Finset.card_le_card (neighbourhood_subset_descendants hki X R)).trans ?_
  refine (card_descendants_le hki _).trans (Nat.mul_le_mul_right _ ?_)
  exact card_neighbourhood_le _ _

/-- Sites near the descendants of two sets are far apart if the sets are. -/
theorem separation (hs : s.Valid) {k i : Fin (s.J+1)} (hki : k ≤ i)
    (A B : Finset (s.LevelSite true i)) (δ : ℕ) (hAB : ∀ a ∈ A, ∀ b ∈ B, δ ≤ siteDist a b)
    (R R' : ℕ) (x y : s.LevelSite true k) :
    letI := s.levelNeZero hs true k
    x ∈ Compact.neighbourhood (descendants s hs true k i A) R →
    y ∈ Compact.neighbourhood (descendants s hs true k i B) R' →
      δ * s.L ^ (i.val - k.val) ≤ siteDist x y + R + R' + 2 * s.L ^ (i.val - k.val) := by
  have := s.levelNeZero hs true k
  intro hx hy
  obtain ⟨a, ha, hxa⟩ := mem_neighbourhood.mp hx
  obtain ⟨b, hb, hyb⟩ := mem_neighbourhood.mp hy
  have h1 := (hAB _ (mem_descendants.mp ha) _ (mem_descendants.mp hb)).trans
    (dist_ancestor_le hs hki a b)
  set K := s.L ^ (i.val - k.val)
  have h2 : δ * K ≤ siteDist a b + 2 * K := by
    have h3 : (δ - 2) * K ≤ siteDist a b :=
      (Nat.mul_le_mul_right K (Nat.sub_le_iff_le_add.mpr h1)).trans
        (Nat.div_mul_le_self _ _)
    have h4 : δ * K ≤ (δ - 2 + 2) * K := Nat.mul_le_mul_right K le_tsub_add
    rw [add_mul] at h4
    exact h4.trans (Nat.add_le_add_right h3 _)
  have h5 := Bg.PathGeometry.dist_triangle a x b
  have h6 := Bg.PathGeometry.dist_triangle x y b
  rw [Bg.PathGeometry.dist_comm a x] at h5
  omega

end SigmaModel.CalPosteriorCovariance

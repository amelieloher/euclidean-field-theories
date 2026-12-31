module

public import SigmaModel.Defs.Moves.Match
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Squares around a set of sites, matches and torus symmetries (P2:L1726, L1769)

`thick A K` is the set of sites within max-distance `K` of the core `A` of a label. A `Match` of
neighbourhoods is, near its core, a reflection of coordinates followed by a translation: it
preserves max-distances there, and takes squares onto squares. So a rule defined from the core by
max-distances and adjacency is transported exactly. Torus symmetries do the same everywhere.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.MovesMixture

variable {R R' : ℕ}

/-! ### Distances -/

theorem siteDist_comm' (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

theorem siteMaxDist_comm' (x y : Site R R) : siteMaxDist x y = siteMaxDist y x := by
  unfold siteMaxDist
  rw [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

theorem siteDist_le_two_mul (x y : Site R R) : siteDist x y ≤ 2 * siteMaxDist x y := by
  unfold siteDist siteMaxDist
  omega

theorem siteMaxDist_le_siteDist (x y : Site R R) : siteMaxDist x y ≤ siteDist x y := by
  unfold siteMaxDist siteDist
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem siteMaxDist_self (x : Site R R) : siteMaxDist x x = 0 := by
  simp [siteMaxDist]

theorem natAbs_valMinAbs_cast_le [NeZero R] (a : ℤ) : (a : ZMod R).valMinAbs.natAbs ≤ a.natAbs :=
  ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- A short integer is its own least representative. -/
theorem valMinAbs_cast_of_small [NeZero R] {a : ℤ} (h : 2 * a.natAbs < R) :
    (a : ZMod R).valMinAbs = a := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩
  · omega
  · omega

theorem siteMaxDist_triangle [NeZero R] (x y z : Site R R) :
    siteMaxDist x z ≤ siteMaxDist x y + siteMaxDist y z := by
  have h (a b c : ZMod R) : (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
    have he : a - c = (((a - b).valMinAbs + (b - c).valMinAbs : ℤ) : ZMod R) := by
      push_cast [ZMod.coe_valMinAbs]
      ring
    rw [he]
    exact (natAbs_valMinAbs_cast_le _).trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold siteMaxDist
  omega

/-! ### Squares around a set -/

/-- The sites within max-distance `K` of `A`. -/
@[expose] def thick [NeZero R] (A : Finset (Site R R)) (K : ℕ) : Finset (Site R R) :=
  Finset.univ.filter fun x => ∃ a ∈ A, siteMaxDist x a ≤ K

theorem mem_thick [NeZero R] {A : Finset (Site R R)} {K : ℕ} {x : Site R R} :
    x ∈ thick A K ↔ ∃ a ∈ A, siteMaxDist x a ≤ K := by
  simp [thick]

theorem subset_thick [NeZero R] (A : Finset (Site R R)) (K : ℕ) : A ⊆ thick A K :=
  fun a ha => mem_thick.mpr ⟨a, ha, by simp [siteMaxDist_self]⟩

theorem thick_mono [NeZero R] (A : Finset (Site R R)) {K K' : ℕ} (h : K ≤ K') :
    thick A K ⊆ thick A K' := fun x hx => by
  obtain ⟨a, ha, h1⟩ := mem_thick.mp hx
  exact mem_thick.mpr ⟨a, ha, h1.trans h⟩

theorem ball_subset_thick [NeZero R] {A : Finset (Site R R)} {c : Site R R} {r K : ℕ}
    (hc : c ∈ A) (h : r ≤ K) : ball c r ⊆ thick A K := fun x hx =>
  mem_thick.mpr ⟨c, hc, by
    rw [siteMaxDist_comm']
    exact ((CompactPass.mem_ball_iff c x r).mp hx).trans h⟩

theorem thick_subset_ball [NeZero R] {A : Finset (Site R R)} {c : Site R R} {r K : ℕ}
    (hc : ∀ a ∈ A, siteMaxDist a c ≤ r) : thick A K ⊆ ball c (K + r) := fun x hx => by
  obtain ⟨a, ha, h1⟩ := mem_thick.mp hx
  rw [CompactPass.mem_ball_iff, siteMaxDist_comm']
  exact (siteMaxDist_triangle x a c).trans (Nat.add_le_add h1 (hc a ha))

theorem thick_subset_neighbourhood [NeZero R] {A B : Finset (Site R R)} {K s : ℕ}
    (h : A ⊆ B) (hK : 2 * K ≤ s) : thick A K ⊆ neighbourhood B s := fun x hx => by
  obtain ⟨a, ha, h1⟩ := mem_thick.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, h ha,
    (siteDist_le_two_mul x a).trans (by omega)⟩

/-- A square has a bounded number of sites. -/
theorem card_ball_le (c : Site R R) (r : ℕ) : (ball c r).card ≤ (2 * r + 1) ^ 2 := by
  refine (Finset.card_image_le).trans ?_
  simp [sq]

theorem card_thick_le [NeZero R] (A : Finset (Site R R)) (K : ℕ) :
    (thick A K).card ≤ A.card * (2 * K + 1) ^ 2 := by
  have h : thick A K ⊆ A.biUnion fun a => ball a K := fun x hx => by
    obtain ⟨a, ha, h1⟩ := mem_thick.mp hx
    refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
    rw [CompactPass.mem_ball_iff, siteMaxDist_comm']
    exact h1
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_sum fun a _ => card_ball_le a K).trans (by simp)

/-! ### Matches -/

section Match

variable [NeZero R] [NeZero R'] {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
  (m : Match A A' s)

theorem mem_nbhd {x : Site R R} {r : ℕ} :
    x ∈ neighbourhood A r ↔ ∃ a ∈ A, siteDist x a ≤ r := by
  simp [neighbourhood]

include m in
theorem match_sides : R ≤ R' := by
  cases h : m.sameGrid
  · exact (m.cross h).1
  · exact (m.same_side h).le

/-- Near the core a match reflects the coordinate differences. -/
theorem match_sub (x y : neighbourhood A s) {r k : ℕ} (hx : x.val ∈ neighbourhood A r)
    (hy : siteMaxDist y.val x.val ≤ k) (hrk : r + 2 * k ≤ s) :
    (m.equiv y).val.1 - (m.equiv x).val.1 =
      ((m.sign 0 * (y.val.1 - x.val.1).valMinAbs : ℤ) : ZMod R') ∧
    (m.equiv y).val.2 - (m.equiv x).val.2 =
      ((m.sign 1 * (y.val.2 - x.val.2).valMinAbs : ℤ) : ZMod R') := by
  obtain ⟨a, ha, hxa⟩ := mem_nbhd.mp hx
  have hcx := m.coordinate x
  have hcy := m.coordinate y
  have hya : siteDist y.val a ≤ r + 2 * k := by
    have h1 := Bg.PathGeometry.dist_triangle y.val x.val a
    have h2 := siteDist_le_two_mul y.val x.val
    omega
  have key : ∀ (j : Fin 2) (xj yj aj : ZMod R) (u v : ZMod R'),
      (![(x.val.1.val : ℤ), (x.val.2.val : ℤ)] j) = (xj.val : ℤ) →
      (![(y.val.1.val : ℤ), (y.val.2.val : ℤ)] j) = (yj.val : ℤ) →
      (![a.1.val, a.2.val] j) = aj.val →
      (![((m.equiv x).val.1.val : ℤ), ((m.equiv x).val.2.val : ℤ)] j) = (u.val : ℤ) →
      (![((m.equiv y).val.1.val : ℤ), ((m.equiv y).val.2.val : ℤ)] j) = (v.val : ℤ) →
      (xj - aj).valMinAbs.natAbs ≤ r → (yj - aj).valMinAbs.natAbs ≤ r + 2 * k →
      (yj - xj).valMinAbs.natAbs ≤ k →
      v - u = ((m.sign j * (yj - xj).valMinAbs : ℤ) : ZMod R') := by
    intro j xj yj aj u v e1 e2 e3 e4 e5 d1 d2 d3
    have h1 := hcx j
    have h2 := hcy j
    rw [e1, e4] at h1
    rw [e2, e5] at h2
    push_cast
    cases hg : m.sameGrid
    case true =>
      have hR := m.same_side hg
      subst hR
      rw [ZMod.coe_valMinAbs]
      simp only [hg, ite_true] at h1 h2
      have h1' := congrArg (fun z : ℤ => (z : ZMod R)) h1
      have h2' := congrArg (fun z : ℤ => (z : ZMod R)) h2
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h1' h2'
      rw [h1', h2']
      ring
    case false =>
      simp only [hg, Bool.false_eq_true, ite_false] at h1 h2
      have hsign : m.sign j = 1 := (m.cross hg).2 j
      have hmar : s + 1 ≤ ![a.1.val, a.2.val] j ∧ ![a.1.val, a.2.val] j + s + 2 ≤ R :=
        m.margin a ha j (Or.inl hg)
      rw [e3] at hmar
      rw [hsign] at h1 h2 ⊢
      have hu : u = ((xj.val : ℤ) : ZMod R') + (m.shift j : ZMod R') := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
        rw [h1]
        push_cast
        ring
      have hv : v = ((yj.val : ℤ) : ZMod R') + (m.shift j : ZMod R') := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h2
        rw [h2]
        push_cast
        ring
      have hval : ∀ z : ZMod R, (z - aj).valMinAbs.natAbs ≤ s →
          (z.val : ℤ) = aj.val + (z - aj).valMinAbs := by
        intro z hz
        have hlt : (aj.val : ℤ) + (z - aj).valMinAbs < R := by omega
        have h0 : (0 : ℤ) ≤ aj.val + (z - aj).valMinAbs := by omega
        have hz' : (((aj.val : ℤ) + (z - aj).valMinAbs : ℤ) : ZMod R) = z := by
          push_cast [ZMod.coe_valMinAbs]
          rw [ZMod.natCast_zmod_val]
          ring
        have := ZMod.val_intCast (n := R) ((aj.val : ℤ) + (z - aj).valMinAbs)
        rw [hz', Int.emod_eq_of_lt h0 hlt] at this
        exact this
      have hx' := hval xj (by omega)
      have hy' := hval yj (by omega)
      have hdiff : (yj.val : ℤ) - xj.val = (yj - xj).valMinAbs := by
        have h3 : ((((yj - aj).valMinAbs - (xj - aj).valMinAbs) - (yj - xj).valMinAbs : ℤ) :
            ZMod R) = 0 := by
          push_cast [ZMod.coe_valMinAbs]
          ring
        have h4 := Int.eq_zero_of_abs_lt_dvd
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3) (by rw [abs_lt]; omega)
        omega
      rw [hu, hv, Int.cast_one, one_mul, ← hdiff]
      push_cast
      ring
  have hxa' : (x.val.1 - a.1).valMinAbs.natAbs ≤ r ∧ (x.val.2 - a.2).valMinAbs.natAbs ≤ r := by
    unfold siteDist at hxa
    omega
  have hya' : (y.val.1 - a.1).valMinAbs.natAbs ≤ r + 2 * k ∧
      (y.val.2 - a.2).valMinAbs.natAbs ≤ r + 2 * k := by
    unfold siteDist at hya
    omega
  have hd : (y.val.1 - x.val.1).valMinAbs.natAbs ≤ k ∧
      (y.val.2 - x.val.2).valMinAbs.natAbs ≤ k := by
    unfold siteMaxDist at hy
    omega
  exact ⟨key 0 _ _ a.1 _ _ rfl rfl rfl rfl rfl hxa'.1 hya'.1 hd.1,
    key 1 _ _ a.2 _ _ rfl rfl rfl rfl rfl hxa'.2 hya'.2 hd.2⟩

theorem natAbs_sign_mul {s d : ℤ} (hs : s = 1 ∨ s = -1) : (s * d).natAbs = d.natAbs := by
  rcases hs with rfl | rfl <;> simp

/-- A match preserves the max-distance near its core. -/
theorem match_siteMaxDist (x y : neighbourhood A s) {r k : ℕ} (hx : x.val ∈ neighbourhood A r)
    (hy : siteMaxDist y.val x.val ≤ k) (hrk : r + 2 * k ≤ s) (hk : 2 * k < R) :
    siteMaxDist (m.equiv y).val (m.equiv x).val = siteMaxDist y.val x.val := by
  obtain ⟨h1, h2⟩ := match_sub m x y hx hy hrk
  have hR := match_sides m
  have hd : (y.val.1 - x.val.1).valMinAbs.natAbs ≤ k ∧
      (y.val.2 - x.val.2).valMinAbs.natAbs ≤ k := by
    unfold siteMaxDist at hy
    omega
  unfold siteMaxDist
  rw [h1, h2, valMinAbs_cast_of_small (by rw [natAbs_sign_mul (m.sign_ok 0)]; omega),
    valMinAbs_cast_of_small (by rw [natAbs_sign_mul (m.sign_ok 1)]; omega),
    natAbs_sign_mul (m.sign_ok 0), natAbs_sign_mul (m.sign_ok 1)]

/-- Every site near the image of a core point is an image of a site near that point. -/
theorem match_exists (x : neighbourhood A s) {r k : ℕ} (hx : x.val ∈ neighbourhood A r)
    (hrk : r + 2 * k ≤ s) (hk : 2 * k < R) {z : Site R' R'}
    (hz : siteMaxDist z (m.equiv x).val ≤ k) :
    ∃ y : neighbourhood A s, siteMaxDist y.val x.val ≤ k ∧ (m.equiv y).val = z := by
  have hR := match_sides m
  let d1 : ℤ := m.sign 0 * (z.1 - (m.equiv x).val.1).valMinAbs
  let d2 : ℤ := m.sign 1 * (z.2 - (m.equiv x).val.2).valMinAbs
  have hz1 : (z.1 - (m.equiv x).val.1).valMinAbs.natAbs ≤ k ∧
      (z.2 - (m.equiv x).val.2).valMinAbs.natAbs ≤ k := by
    unfold siteMaxDist at hz
    omega
  have hd1 : d1.natAbs ≤ k := by rw [natAbs_sign_mul (m.sign_ok 0)]; exact hz1.1
  have hd2 : d2.natAbs ≤ k := by rw [natAbs_sign_mul (m.sign_ok 1)]; exact hz1.2
  let y : Site R R := (x.val.1 + (d1 : ZMod R), x.val.2 + (d2 : ZMod R))
  have hv1 : (y.1 - x.val.1).valMinAbs = d1 := by
    change (x.val.1 + (d1 : ZMod R) - x.val.1).valMinAbs = d1
    rw [add_sub_cancel_left, valMinAbs_cast_of_small (by omega)]
  have hv2 : (y.2 - x.val.2).valMinAbs = d2 := by
    change (x.val.2 + (d2 : ZMod R) - x.val.2).valMinAbs = d2
    rw [add_sub_cancel_left, valMinAbs_cast_of_small (by omega)]
  have hy : siteMaxDist y x.val ≤ k := by
    unfold siteMaxDist
    rw [hv1, hv2]
    omega
  have hmem : y ∈ neighbourhood A s := by
    obtain ⟨a, ha, hxa⟩ := mem_nbhd.mp hx
    refine mem_nbhd.mpr ⟨a, ha, ?_⟩
    have h1 := Bg.PathGeometry.dist_triangle y x.val a
    have h2 := siteDist_le_two_mul y x.val
    omega
  refine ⟨⟨y, hmem⟩, hy, ?_⟩
  obtain ⟨h1, h2⟩ := match_sub m x ⟨y, hmem⟩ hx hy hrk
  have hsq : ∀ j : Fin 2, m.sign j * m.sign j = 1 := fun j => by
    rcases m.sign_ok j with h | h <;> simp [h]
  rw [hv1] at h1
  rw [hv2] at h2
  have e1 : m.sign 0 * d1 = (z.1 - (m.equiv x).val.1).valMinAbs := by
    change m.sign 0 * (m.sign 0 * _) = _
    rw [← mul_assoc, hsq, one_mul]
  have e2 : m.sign 1 * d2 = (z.2 - (m.equiv x).val.2).valMinAbs := by
    change m.sign 1 * (m.sign 1 * _) = _
    rw [← mul_assoc, hsq, one_mul]
  rw [e1, ZMod.coe_valMinAbs, sub_left_inj] at h1
  rw [e2, ZMod.coe_valMinAbs, sub_left_inj] at h2
  exact Prod.ext h1 h2

/-- The same, in both directions. -/
theorem match_siteMaxDist_le_iff (x y : neighbourhood A s) {r k : ℕ}
    (hx : x.val ∈ neighbourhood A r) (hrk : r + 2 * k ≤ s) (hk : 2 * k < R) :
    siteMaxDist y.val x.val ≤ k ↔ siteMaxDist (m.equiv y).val (m.equiv x).val ≤ k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [match_siteMaxDist m x y hx h hrk hk]
    exact h
  · obtain ⟨w, hw, he⟩ := match_exists m x hx hrk hk h
    have : w = y := m.equiv.injective (Subtype.ext he)
    exact this ▸ hw

/-- Squares around corresponding cores correspond. -/
theorem match_mem_thick {C : Finset (Site R R)} {C' : Finset (Site R' R')} (hC : C ⊆ A)
    (hC' : C' ⊆ A') (hCC : ∀ x : neighbourhood A s, x.val ∈ C ↔ (m.equiv x).val ∈ C')
    {K : ℕ} (hK : 2 * K ≤ s) (hKR : 2 * K < R) (x : neighbourhood A s) :
    x.val ∈ thick C K ↔ (m.equiv x).val ∈ thick C' K := by
  have hmem : ∀ a ∈ C, a ∈ neighbourhood A s := fun a ha =>
    mem_nbhd.mpr ⟨a, hC ha, by simp [siteDist]⟩
  have h0 : ∀ a ∈ C, a ∈ neighbourhood A 0 := fun a ha =>
    mem_nbhd.mpr ⟨a, hC ha, by simp [siteDist]⟩
  rw [mem_thick, mem_thick]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨(m.equiv ⟨a, hmem a ha⟩).val, (hCC _).mp ha, ?_⟩
    exact (match_siteMaxDist_le_iff m ⟨a, hmem a ha⟩ x (h0 a ha) (by omega) hKR).mp h
  · rintro ⟨a', ha', h⟩
    have ha'' : a' ∈ neighbourhood A' s := mem_nbhd.mpr ⟨a', hC' ha', by simp [siteDist]⟩
    let a := m.equiv.symm ⟨a', ha''⟩
    have he : (m.equiv a).val = a' := by simp [a]
    have haC : a.val ∈ C := (hCC a).mpr (by rw [he]; exact ha')
    refine ⟨a.val, haC, ?_⟩
    refine (match_siteMaxDist_le_iff m a x (h0 _ haC) (by omega) hKR).mpr ?_
    rw [he]
    exact h

end Match

/-! ### Torus symmetries -/

theorem torusSymmetry_siteDist {σ : Site R R ≃ Site R R} (h : TorusSymmetry σ) (x y : Site R R) :
    siteDist (σ x) (σ y) = siteDist x y := by
  rcases h with ⟨a, h⟩ | h | h
  · simp [siteDist, h]
  · have he : -x.1 - -y.1 = -(x.1 - y.1) := by ring
    unfold siteDist
    rw [h x, h y]
    dsimp only
    rw [he, ZMod.natAbs_valMinAbs_neg]
  · unfold siteDist
    rw [h x, h y]
    exact add_comm _ _

theorem torusSymmetry_siteMaxDist {σ : Site R R ≃ Site R R} (h : TorusSymmetry σ)
    (x y : Site R R) : siteMaxDist (σ x) (σ y) = siteMaxDist x y := by
  rcases h with ⟨a, h⟩ | h | h
  · simp [siteMaxDist, h]
  · have he : -x.1 - -y.1 = -(x.1 - y.1) := by ring
    unfold siteMaxDist
    rw [h x, h y]
    dsimp only
    rw [he, ZMod.natAbs_valMinAbs_neg]
  · unfold siteMaxDist
    rw [h x, h y]
    exact max_comm _ _

theorem torusSymmetry_thick [NeZero R] {σ : Site R R ≃ Site R R} (h : TorusSymmetry σ)
    (C : Finset (Site R R)) (K : ℕ) :
    thick (C.map σ.toEmbedding) K = (thick C K).map σ.toEmbedding := by
  ext x
  obtain ⟨y, rfl⟩ := σ.surjective x
  change σ y ∈ thick (C.map σ.toEmbedding) K ↔
    σ.toEmbedding y ∈ (thick C K).map σ.toEmbedding
  rw [Finset.mem_map']
  simp only [mem_thick, Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
    torusSymmetry_siteMaxDist h]

end SigmaModel.MovesMixture

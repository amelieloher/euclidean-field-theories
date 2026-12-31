module

public import SigmaModel.Proofs.Moves.ReflectedIsolate.Axis

/-!
# Copy neighbourhoods for CompactReflectedIsolate (P2:L1201–1207)
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.ReflectedIsolate

abbrev Half := Bool × Bool

variable {R : ℕ}

/-- Affine coordinate traversal as a permutation of the full cyclic group. -/
def axisEquiv (a : ZMod R) (m : ℕ) (S I : Bool) : ZMod R ≃ ZMod R where
  toFun := axisCopy a m S I
  invFun x := if I then axisCopy a m S I 0 - x else x - axisCopy a m S I 0
  left_inv x := by cases I <;> simp [axisCopy]
  right_inv x := by cases I <;> simp [axisCopy]

def copyEquiv (a : Site R R) (m : ℕ) (S I : Half) : Site R R ≃ Site R R :=
  (axisEquiv a.1 m S.1 I.1).prodCongr (axisEquiv a.2 m S.2 I.2)

theorem copyEquiv_dist (a : Site R R) (m : ℕ) (S I : Half) (x y : Site R R) :
    siteDist (copyEquiv a m S I x) (copyEquiv a m S I y) = siteDist x y := by
  unfold siteDist
  exact congrArg₂ (· + ·) (axisCopy_distance _ _ _ _ _ _) (axisCopy_distance _ _ _ _ _ _)

theorem copyEquiv_original (a x : Site R R) (m : ℕ) :
    copyEquiv a m (false,false) (false,false) x = a + x :=
  Prod.ext (axisCopy_original _ _ _) (axisCopy_original _ _ _)

/-- All offsets of the changed set are strictly within the interval. -/
structure Geometry (R : ℕ) [NeZero R] where
  a : Site R R
  m : ℕ
  s : ℕ
  side : 2 ≤ m
  large : 100*m ≤ R
  offsets : Finset (Site R R)
  interior : ∀ x ∈ offsets,
    s+3 ≤ x.1.val ∧ x.1.val+s+3 ≤ m ∧ s+3 ≤ x.2.val ∧ x.2.val+s+3 ≤ m

variable [NeZero R] (H : Geometry R)

def copySet (S I : Half) : Finset (Site R R) :=
  H.offsets.map (copyEquiv H.a H.m S I).toEmbedding

def folded (S : Half) (x : Site R R) : Site R R :=
  (reflectedAxis H.a.1 H.m S.1 x.1, reflectedAxis H.a.2 H.m S.2 x.2)

theorem mem_neighbourhood_iff (B : Finset (Site R R)) (r : ℕ) (x : Site R R) :
    x ∈ neighbourhood B r ↔ ∃ y ∈ B, siteDist x y ≤ r := by
  simp [neighbourhood]

theorem neighbourhood_copy (S I : Half) (r : ℕ) (x : Site R R) :
    copyEquiv H.a H.m S I x ∈ neighbourhood (copySet H S I) r ↔
      x ∈ neighbourhood H.offsets r := by
  simp only [mem_neighbourhood_iff, copySet, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hd⟩
    exact ⟨y, hy, by simpa only [Equiv.toEmbedding_apply, copyEquiv_dist] using hd⟩
  · rintro ⟨y, hy, hd⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rwa [Equiv.toEmbedding_apply, copyEquiv_dist]⟩

theorem offset_near {x : Site R R} {r : ℕ} (hr : r ≤ H.s+1)
    (hx : x ∈ neighbourhood H.offsets r) :
    0 < x.1.val ∧ x.1.val < H.m ∧ 0 < x.2.val ∧ x.2.val < H.m := by
  obtain ⟨y, hy, hd⟩ := (mem_neighbourhood_iff _ _ _).mp hx
  have h := H.interior y hy
  unfold siteDist at hd
  have aux (u v : ZMod R) (hl : H.s+3 ≤ v.val) (hh : v.val+H.s+3 ≤ H.m)
      (hd : (u-v).valMinAbs.natAbs ≤ r) : 0 < u.val ∧ u.val < H.m := by
    obtain ⟨k, hk, hkm, he⟩ := axisCopy_near (0 : ZMod R) H.m r v.val false false
      (by omega) u (by simpa [axisCopy_original, ZMod.natCast_zmod_val] using hd)
    rw [axisCopy_original, zero_add] at he
    have := H.large
    rw [he, ZMod.val_natCast_of_lt (by omega : k < R)]
    exact ⟨hk, hkm⟩
  exact ⟨(aux _ _ h.1 h.2.1 (by omega)).1, (aux _ _ h.1 h.2.1 (by omega)).2,
    (aux _ _ h.2.2.1 h.2.2.2 (by omega)).1, (aux _ _ h.2.2.1 h.2.2.2 (by omega)).2⟩

theorem fold_copy (S I : Half) (x : Site R R)
    (hx : x.1.val ≤ H.m ∧ x.2.val ≤ H.m) :
    folded H S (copyEquiv H.a H.m S I x) = H.a + x := by
  have hR : 2*H.m < R := by have := H.large; have := H.side; omega
  apply Prod.ext
  · change reflectedAxis H.a.1 H.m S.1 (axisCopy H.a.1 H.m S.1 I.1 x.1) = H.a.1+x.1
    rw [← ZMod.natCast_zmod_val x.1, reflectedAxis_copy _ _ hR _ _ _ hx.1]
  · change reflectedAxis H.a.2 H.m S.2 (axisCopy H.a.2 H.m S.2 I.2 x.2) = H.a.2+x.2
    rw [← ZMod.natCast_zmod_val x.2, reflectedAxis_copy _ _ hR _ _ _ hx.2]

theorem copies_separate (S I J : Half) (x y : Site R R)
    (hx : 0 < x.1.val ∧ x.1.val < H.m ∧ 0 < x.2.val ∧ x.2.val < H.m)
    (hy : 0 < y.1.val ∧ y.1.val < H.m ∧ 0 < y.2.val ∧ y.2.val < H.m)
    (he : copyEquiv H.a H.m S I x = copyEquiv H.a H.m S J y) : I = J := by
  have hR : 2*H.m < R := by have := H.large; have := H.side; omega
  apply Prod.ext
  · by_contra h
    have hf := congrArg Prod.fst he
    change axisCopy H.a.1 H.m S.1 I.1 x.1 = axisCopy H.a.1 H.m S.1 J.1 y.1 at hf
    rw [← ZMod.natCast_zmod_val x.1, ← ZMod.natCast_zmod_val y.1] at hf
    exact axisCopy_separate _ _ hR _ _ _ h _ _ ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ hf
  · by_contra h
    have hf := congrArg Prod.snd he
    change axisCopy H.a.2 H.m S.2 I.2 x.2 = axisCopy H.a.2 H.m S.2 J.2 y.2 at hf
    rw [← ZMod.natCast_zmod_val x.2, ← ZMod.natCast_zmod_val y.2] at hf
    exact axisCopy_separate _ _ hR _ _ _ h _ _ ⟨hx.2.2.1,hx.2.2.2⟩ ⟨hy.2.2.1,hy.2.2.2⟩ hf

theorem copy_neigh_disjoint (S I J : Half) (r : ℕ) (hr : r ≤ H.s+1)
    (x : Site R R) (hx : x ∈ neighbourhood (copySet H S I) r)
    (hy : x ∈ copySet H S J) : I = J := by
  let e := copyEquiv H.a H.m S I
  have h : e (e.symm x) = x := e.apply_symm_apply x
  have hnear : e.symm x ∈ neighbourhood H.offsets r := by
    apply (neighbourhood_copy H S I r _).mp
    rw [show copyEquiv H.a H.m S I (e.symm x) = x from h]
    exact hx
  obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hy
  have hi := H.interior y hy
  exact copies_separate H S I J _ y (offset_near H hr hnear)
    ⟨by omega, by omega, by omega, by omega⟩ (h.trans he.symm)

theorem folded_preimage (S : Half) (x : Site R R) :
    folded H S x ∈ copySet H (false,false) (false,false) ↔
      ∃ I : Half, x ∈ copySet H S I := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
    rw [Equiv.toEmbedding_apply, copyEquiv_original] at he
    have hi := H.interior y hy
    have hR : H.m < R := by have := H.large; have := H.side; omega
    have hf := congrArg Prod.fst he.symm
    have hg := congrArg Prod.snd he.symm
    change reflectedAxis H.a.1 H.m S.1 x.1 = H.a.1+y.1 at hf
    change reflectedAxis H.a.2 H.m S.2 x.2 = H.a.2+y.2 at hg
    rw [← ZMod.natCast_zmod_val y.1] at hf
    rw [← ZMod.natCast_zmod_val y.2] at hg
    obtain ⟨i, hi'⟩ := axisCopy_exhaust _ _ hR _ _ _ ⟨by omega, by omega⟩ hf
    obtain ⟨j, hj'⟩ := axisCopy_exhaust _ _ hR _ _ _ ⟨by omega, by omega⟩ hg
    refine ⟨(i,j), Finset.mem_map.mpr ⟨y, hy, ?_⟩⟩
    rw [ZMod.natCast_zmod_val] at hi' hj'
    exact Prod.ext hi'.symm hj'.symm
  · rintro ⟨I, hx⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hi := H.interior y hy
    exact Finset.mem_map.mpr ⟨y, hy,
      (copyEquiv_original _ _ _).trans (fold_copy H S I y ⟨by omega, by omega⟩).symm⟩

def unionHalf (S I : Half) : Half := (S.1 || I.1, S.2 || I.2)

def matchSign (S I : Bool) : ℤ := if I = (S || I) then 1 else -1

def matchShift (a : ZMod R) (m : ℕ) (S I : Bool) : ℤ :=
  (axisCopy a m false (S || I) 0).val -
    matchSign S I * (axisCopy a m S I 0).val

theorem matchSign_ok (S I : Bool) : matchSign S I = 1 ∨ matchSign S I = -1 := by
  unfold matchSign
  split <;> simp

theorem axis_match_coordinate (a : ZMod R) (m : ℕ) (hR : 100*m ≤ R)
    (S I : Bool) (x : ZMod R) (hx : x.val ≤ m) :
    ((axisCopy a m false (S || I) x).val : ℤ) =
      matchSign S I * (axisCopy a m S I x).val + matchShift a m S I := by
  cases S
  · simp [matchSign, matchShift]
  · have h₁ := axisCopy_val_affine a m hR true I (.inl rfl) x.val hx
    have h₂ := axisCopy_val_affine a m hR false true (.inr rfl) x.val hx
    rw [ZMod.natCast_zmod_val] at h₁ h₂
    cases I <;> simp [matchSign, matchShift] at h₁ h₂ ⊢ <;> omega

theorem axis_match_margin (a : ZMod R) (m s : ℕ) (hR : 100*m ≤ R)
    (S I : Bool) (x : ZMod R) (hx : s+1 ≤ x.val ∧ x.val+s+2 ≤ m)
    (h : matchSign S I ≠ 1 ∨ matchShift a m S I ≠ 0) :
    (s+1 ≤ (axisCopy a m S I x).val ∧ (axisCopy a m S I x).val+s+2 ≤ R) ∧
    (s+1 ≤ (axisCopy a m false (S || I) x).val ∧
      (axisCopy a m false (S || I) x).val+s+2 ≤ R) := by
  cases S
  · simp [matchSign, matchShift] at h
  · have h₁ := axisCopy_margin a m s hR true I (.inl rfl) x.val hx
    have h₂ := axisCopy_margin a m s hR false true (.inr rfl) x.val hx
    rw [ZMod.natCast_zmod_val] at h₁ h₂
    exact ⟨h₁,h₂⟩

/-- The equivalence of graph neighbourhoods induced by a copy permutation. -/
def copyNeighbourhood (S I : Half) (r : ℕ) :
    neighbourhood H.offsets r ≃ neighbourhood (copySet H S I) r where
  toFun x := ⟨copyEquiv H.a H.m S I x, (neighbourhood_copy H S I r _).mpr x.property⟩
  invFun y := ⟨(copyEquiv H.a H.m S I).symm y, (neighbourhood_copy H S I r _).mp
    (by rw [Equiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv x := Subtype.ext (Equiv.apply_symm_apply _ _)

def copyMatch (S I : Half) :
    Match (copySet H S I) (copySet H (false,false) (unionHalf S I)) H.s where
  equiv := (copyNeighbourhood H S I H.s).symm.trans
    (copyNeighbourhood H (false,false) (unionHalf S I) H.s)
  changed x := by
    let z := (copyNeighbourhood H S I H.s).symm x
    have he : copyEquiv H.a H.m S I z.val = x.val :=
      congrArg Subtype.val ((copyNeighbourhood H S I H.s).apply_symm_apply x)
    change x.val ∈ copySet H S I ↔
      copyEquiv H.a H.m (false,false) (unionHalf S I) z.val ∈
        copySet H (false,false) (unionHalf S I)
    rw [← he]
    simp [copySet]
  adjacency x y := by
    let z := (copyNeighbourhood H S I H.s).symm x
    let w := (copyNeighbourhood H S I H.s).symm y
    have hx : copyEquiv H.a H.m S I z.val = x.val :=
      congrArg Subtype.val ((copyNeighbourhood H S I H.s).apply_symm_apply x)
    have hy : copyEquiv H.a H.m S I w.val = y.val :=
      congrArg Subtype.val ((copyNeighbourhood H S I H.s).apply_symm_apply y)
    change siteDist (copyEquiv H.a H.m (false,false) (unionHalf S I) z.val)
      (copyEquiv H.a H.m (false,false) (unionHalf S I) w.val) = 1 ↔
        siteDist x.val y.val = 1
    rw [copyEquiv_dist, ← hx, ← hy, copyEquiv_dist]
  sign j := if j = 0 then matchSign S.1 I.1 else matchSign S.2 I.2
  shift j := if j = 0 then matchShift H.a.1 H.m S.1 I.1 else
    matchShift H.a.2 H.m S.2 I.2
  sign_ok j := by fin_cases j <;> simp [matchSign_ok]
  sameGrid := true
  same_side _ := rfl
  cross h := by cases h
  coordinate x j := by
    let z := (copyNeighbourhood H S I H.s).symm x
    have hx : copyEquiv H.a H.m S I z.val = x.val :=
      congrArg Subtype.val ((copyNeighbourhood H S I H.s).apply_symm_apply x)
    have hi := offset_near H (r := H.s) (by omega) z.property
    fin_cases j
    · have he := axis_match_coordinate H.a.1 H.m H.large S.1 I.1 z.val.1 hi.2.1.le
      have hx₁ : axisCopy H.a.1 H.m S.1 I.1 z.val.1 = x.val.1 := congrArg Prod.fst hx
      rw [hx₁] at he
      exact he
    · have he := axis_match_coordinate H.a.2 H.m H.large S.2 I.2 z.val.2 hi.2.2.2.le
      have hx₂ : axisCopy H.a.2 H.m S.2 I.2 z.val.2 = x.val.2 := congrArg Prod.snd hx
      rw [hx₂] at he
      exact he
  margin x hx j h := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    have hi := H.interior z hz
    fin_cases j
    · exact (axis_match_margin H.a.1 H.m H.s H.large S.1 I.1 z.1
        ⟨by omega, by omega⟩ (by simpa using h)).1
    · exact (axis_match_margin H.a.2 H.m H.s H.large S.2 I.2 z.2
        ⟨by omega, by omega⟩ (by simpa using h)).1
  target_margin y hy j _ h := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    have hi := H.interior z hz
    fin_cases j
    · exact (axis_match_margin H.a.1 H.m H.s H.large S.1 I.1 z.1
        ⟨by omega, by omega⟩ (by simpa using h)).2
    · exact (axis_match_margin H.a.2 H.m H.s H.large S.2 I.2 z.2
        ⟨by omega, by omega⟩ (by simpa using h)).2

/-- The relative offset set attached to a core inclusion. -/
def geometryOfCore (a : Site R R) (m s : ℕ) (hm : 2 ≤ m) (hR : 100*m ≤ R)
    (A : Finset (Site R R)) (hA : A ⊆ squareCore a m (s+3)) : Geometry R where
  a := a
  m := m
  s := s
  side := hm
  large := hR
  offsets := A.map (copyEquiv a m (false,false) (false,false)).symm.toEmbedding
  interior x hx := by
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
    have hy' := hA hy
    unfold squareCore square at hy'
    obtain ⟨k,hk,hky⟩ := Finset.mem_image.mp hy'
    simp only [Finset.mem_product, Finset.mem_range] at hk
    have he' : copyEquiv a m (false,false) (false,false) x = y := by
      rw [← he, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
    rw [copyEquiv_original, ← hky] at he'
    have ex : x.1 = ((s+3+k.1 : ℕ) : ZMod R) := by
      have hf := congrArg Prod.fst he'
      simp only [Prod.fst_add, Nat.cast_add, add_assoc] at hf ⊢
      exact add_left_cancel hf
    have ey : x.2 = ((s+3+k.2 : ℕ) : ZMod R) := by
      have hf := congrArg Prod.snd he'
      simp only [Prod.snd_add, Nat.cast_add, add_assoc] at hf ⊢
      exact add_left_cancel hf
    rw [ex,ey,ZMod.val_natCast_of_lt (by omega : s+3+k.1 < R),
      ZMod.val_natCast_of_lt (by omega : s+3+k.2 < R)]
    omega

theorem geometryOfCore_base (a : Site R R) (m s : ℕ) (hm : 2 ≤ m) (hR : 100*m ≤ R)
    (A : Finset (Site R R)) (hA : A ⊆ squareCore a m (s+3)) :
    copySet (geometryOfCore a m s hm hR A hA) (false,false) (false,false) = A := by
  simp [copySet, geometryOfCore, Finset.map_map]

theorem base_ne_held (x : Site R R) (hx : x ∈ copySet H (false,false) (false,false)) :
    x.1 ≠ held H.a.1 H.m ∧ x.2 ≠ held H.a.2 H.m := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  rw [Equiv.toEmbedding_apply, copyEquiv_original]
  have h := H.interior y hy
  have aux (a u : ZMod R) (hu : 0 < u.val ∧ u.val < H.m) : a+u ≠ held a H.m := by
    intro he
    cases hr : returnRight a H.m
    · have he' : u = (H.m : ZMod R) := by simpa [held,hr] using he
      have hR : H.m < R := by have := H.large; omega
      rw [he', ZMod.val_natCast_of_lt hR] at hu
      omega
    · have he' : u = 0 := by simpa [held,hr] using he
      simp [he'] at hu
  exact ⟨aux _ _ ⟨by omega,by omega⟩, aux _ _ ⟨by omega,by omega⟩⟩

end SigmaModel.ReflectedIsolate

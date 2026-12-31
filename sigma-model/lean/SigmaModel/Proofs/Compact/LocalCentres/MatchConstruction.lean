module

public import SigmaModel.Proofs.Compact.LocalCentres.Patches

/-!
# Matches on small signed neighbourhoods (P2:L1055–1058)

The transport of centred coordinates yields a match when the transformed
axes have the required margins.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

@[expose] def axis {R : ℕ} (x : Site R R) (i : Fin 2) : ZMod R :=
  if i = 0 then x.1 else x.2

@[simp] theorem axis_zero {R : ℕ} (x : Site R R) : axis x 0 = x.1 := by simp [axis]

@[simp] theorem axis_one {R : ℕ} (x : Site R R) : axis x 1 = x.2 := by simp [axis]

theorem axis_reduce {R : ℕ} (z : Lattice) (i : Fin 2) :
    axis (reduceSite R R z) i = (z i : ZMod R) := by
  fin_cases i <;> simp [axis, reduceSite]

theorem axis_add {R : ℕ} (x y : Site R R) (i : Fin 2) :
    axis (x + y) i = axis x i + axis y i := by
  fin_cases i <;> rfl

theorem axis_sub {R : ℕ} (x y : Site R R) (i : Fin 2) :
    axis (x - y) i = axis x i - axis y i := by
  fin_cases i <;> rfl

theorem centered_axis {R : ℕ} (x : Site R R) (i : Fin 2) :
    centeredSite x i = (axis x i).valMinAbs := by
  fin_cases i <;> rfl

private theorem axis_cast_add {R : ℕ} [NeZero R] (a : ZMod R) (z : ℤ)
    (h₁ : 0 ≤ (a.val : ℤ) + z) (h₂ : (a.val : ℤ) + z < R) :
    ((a + (z : ZMod R)).val : ℤ) = (a.val : ℤ) + z := by
  rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast (R := ZMod R) a.val,
    ← Int.cast_add, ZMod.val_intCast, Int.emod_eq_of_lt h₁ h₂]
  simp

theorem axis_val_centered_delta {R : ℕ} [NeZero R] (o y : Site R R)
    (i : Fin 2) (s : ℕ) (hy : siteDist o y ≤ s)
    (hlo : s + 1 ≤ (axis o i).val) (hhi : (axis o i).val + s + 2 ≤ R) :
    ((axis y i).val : ℤ) = (axis o i).val + centeredSite (y - o) i := by
  have hz := centered_coord_small o y s hy i
  have he : axis o i + (centeredSite (y - o) i : ZMod R) = axis y i := by
    rw [centered_axis, ZMod.coe_valMinAbs, axis_sub]
    abel
  rw [← he]
  exact axis_cast_add _ _ (by omega) (by omega)

theorem patchTransport_axis {R R' : ℕ} [NeZero R] [NeZero R']
    (o : Site R R) (o' : Site R' R') (sgn : Fin 2 → ℤ) (y : Site R R) (i : Fin 2) :
    axis (patchTransport o o' sgn y) i =
      axis o' i + ((sgn i * centeredSite (y - o) i : ℤ) : ZMod R') := by
  rw [patchTransport, axis_add, axis_reduce]

private theorem same_axis_coordinate {R : ℕ} [NeZero R]
    (o o' y : Site R R) (sgn : Fin 2 → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (s : ℕ) (hy : siteDist o y ≤ s) (i : Fin 2)
    (hm : sgn i ≠ 1 ∨ axis o i ≠ axis o' i →
      s + 1 ≤ (axis o i).val ∧ (axis o i).val + s + 2 ≤ R ∧
      s + 1 ≤ (axis o' i).val ∧ (axis o' i).val + s + 2 ≤ R) :
    ((axis (patchTransport o o' sgn y) i).val : ℤ) =
      sgn i * (axis y i).val + ((axis o' i).val - sgn i * (axis o i).val) := by
  by_cases h : sgn i = 1 ∧ axis o i = axis o' i
  · have he : axis (patchTransport o o' sgn y) i = axis y i := by
      rw [patchTransport_axis, h.1, ← h.2, one_mul,
        centered_axis, ZMod.coe_valMinAbs, axis_sub]
      abel
    rw [he, h.1, h.2]
    ring
  · have hm' := hm (by tauto)
    have hraw := axis_val_centered_delta o y i s hy hm'.1 hm'.2.1
    have hz := centered_coord_small o y s hy i
    rw [patchTransport_axis, axis_cast_add (axis o' i) (sgn i * centeredSite (y - o) i) (by
          rcases hs i with e | e <;> rw [e] <;> omega) (by
          rcases hs i with e | e <;> rw [e] <;> omega), hraw]
    ring

/-- A signed match on one periodic grid, with room on both transformed axes. -/
@[expose] def samePatchMatch {R : ℕ} [NeZero R]
    (o o' : Site R R) (sgn : Fin 2 → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (s : ℕ) (hR : 4 * s < R)
    (hm : ∀ i, sgn i ≠ 1 ∨ axis o i ≠ axis o' i →
      s + 1 ≤ (axis o i).val ∧ (axis o i).val + s + 2 ≤ R ∧
      s + 1 ≤ (axis o' i).val ∧ (axis o' i).val + s + 2 ≤ R) :
    Match ({o} : Finset (Site R R)) ({o'} : Finset (Site R R)) s where
  equiv := patchEquiv o o' sgn hs s (by omega) (by omega)
  changed y := by
    have hd := patchTransport_dist o o' sgn hs (r := s) (by omega)
      ((mem_neighbourhood_singleton _ _ _).mp y.property)
    change (y.val ∈ ({o} : Finset _) ↔ patchTransport o o' sgn y ∈ ({o'} : Finset _))
    simp only [Finset.mem_singleton]
    have h₁ : y.val = o ↔ siteDist o y.val = 0 := by rw [dist_zero_iff, eq_comm]
    have h₂ : patchTransport o o' sgn y.val = o' ↔
        siteDist o' (patchTransport o o' sgn y.val) = 0 := by rw [dist_zero_iff, eq_comm]
    rw [h₁, h₂, hd]
  adjacency y z := by
    change siteDist (patchTransport o o' sgn y) (patchTransport o o' sgn z) = 1 ↔
      siteDist y.val z.val = 1
    rw [patchTransport_pair_dist o o' sgn hs hR hR
      ((mem_neighbourhood_singleton _ _ _).mp y.property)
      ((mem_neighbourhood_singleton _ _ _).mp z.property)]
  sign := sgn
  shift i := (axis o' i).val - sgn i * (axis o i).val
  sign_ok := hs
  sameGrid := true
  same_side _ := rfl
  cross h := by cases h
  coordinate y i := by
    have h := same_axis_coordinate o o' y sgn hs s
      ((mem_neighbourhood_singleton _ _ _).mp y.property) i (hm i)
    fin_cases i <;> simpa [patchEquiv] using h
  margin y hy i hi := by
    have hy' := Finset.mem_singleton.mp hy
    subst y
    have h := hm i (by
      rcases hi with hf | hi
      · cases hf
      rcases hi with hi | hi
      · exact Or.inl hi
      · by_cases hs' : sgn i = 1
        · right
          intro he
          apply hi
          simp [hs', he]
        · exact Or.inl hs')
    fin_cases i <;> simpa using ⟨h.1, h.2.1⟩
  target_margin y hy i _ hi := by
    have hy' := Finset.mem_singleton.mp hy
    subst y
    have h := hm i (by
      rcases hi with hi | hi
      · exact Or.inl hi
      · by_cases hs' : sgn i = 1
        · right
          intro he
          apply hi
          simp [hs', he]
        · exact Or.inl hs')
    fin_cases i <;> simpa using ⟨h.2.2.1, h.2.2.2⟩

/-- A cross-grid match needs margins only in the smaller grid. -/
@[expose] def crossPatchMatch {R R' : ℕ} [NeZero R] [NeZero R']
    (o : Site R R) (o' : Site R' R') (s : ℕ) (hR : 4 * s < R)
    (hside : R ≤ R')
    (hm : ∀ i, s + 1 ≤ (axis o i).val ∧ (axis o i).val + s + 2 ≤ R) :
    Match ({o} : Finset (Site R R)) ({o'} : Finset (Site R' R')) s where
  equiv := patchEquiv o o' (fun _ => 1) (fun _ => .inl rfl) s (by omega) (by omega)
  changed y := by
    have hd := patchTransport_dist o o' (fun _ => 1) (fun _ => .inl rfl)
      (r := s) (by omega) ((mem_neighbourhood_singleton _ _ _).mp y.property)
    change (y.val ∈ ({o} : Finset _) ↔ patchTransport o o' (fun _ => 1) y ∈ ({o'} : Finset _))
    simp only [Finset.mem_singleton]
    have h₁ : y.val = o ↔ siteDist o y.val = 0 := by rw [dist_zero_iff, eq_comm]
    have h₂ : patchTransport o o' (fun _ => 1) y.val = o' ↔
        siteDist o' (patchTransport o o' (fun _ => 1) y.val) = 0 := by
      rw [dist_zero_iff, eq_comm]
    rw [h₁, h₂, hd]
  adjacency y z := by
    change siteDist (patchTransport o o' (fun _ => 1) y) (patchTransport o o' (fun _ => 1) z)
      = 1 ↔ siteDist y.val z.val = 1
    rw [patchTransport_pair_dist o o' (fun _ => 1) (fun _ => .inl rfl) hR (by omega)
      ((mem_neighbourhood_singleton _ _ _).mp y.property)
      ((mem_neighbourhood_singleton _ _ _).mp z.property)]
  sign := fun _ => 1
  shift i := (axis o' i).val - (axis o i).val
  sign_ok _ := .inl rfl
  sameGrid := false
  same_side h := by cases h
  cross _ := ⟨hside, fun _ => rfl⟩
  coordinate y i := by
    have hraw := axis_val_centered_delta o y i s
      ((mem_neighbourhood_singleton _ _ _).mp y.property) (hm i).1 (hm i).2
    have h : ((axis (patchTransport o o' (fun _ => 1) y) i).val : ZMod R') =
        (((axis y.val i).val : ℤ) + ((axis o' i).val - (axis o i).val) : ℤ) := by
      rw [ZMod.natCast_zmod_val, patchTransport_axis, one_mul, hraw]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    fin_cases i <;> simpa [patchEquiv] using h
  margin y hy i _ := by
    have hy' := Finset.mem_singleton.mp hy
    subst y
    have h := hm i
    fin_cases i <;> simpa using h
  target_margin _ _ _ h := by cases h

private theorem axis_val_vector {R : ℕ} (z : Site R R) (i : Fin 2) :
    (![ (z.1.val : ℤ), (z.2.val : ℤ)] : Fin 2 → ℤ) i = (axis z i).val := by
  fin_cases i <;> rfl

theorem match_center {R R' : ℕ} [NeZero R] [NeZero R']
    (o : Site R R) (o' : Site R' R') {s : ℕ}
    (m : Match ({o} : Finset _) ({o'} : Finset _) s) :
    (m.equiv ⟨o, (mem_neighbourhood_singleton _ _ _).2 (by simp [siteDist])⟩ :
      Site R' R') = o' := by
  have h := (m.changed ⟨o, (mem_neighbourhood_singleton _ _ _).2
    (by simp [siteDist])⟩).mp (Finset.mem_singleton_self o)
  exact Finset.mem_singleton.mp h

/-- Every match of singleton neighbourhoods is its signed transport. -/
theorem match_equiv_eq_transport {R R' : ℕ} [NeZero R] [NeZero R']
    (o : Site R R) (o' : Site R' R') {s : ℕ}
    (m : Match ({o} : Finset _) ({o'} : Finset _) s)
    (y : neighbourhood ({o} : Finset _) s) :
    (m.equiv y : Site R' R') = patchTransport o o' m.sign y := by
  let c : neighbourhood ({o} : Finset _) s :=
    ⟨o, (mem_neighbourhood_singleton _ _ _).2 (by simp [siteDist])⟩
  have hc : (m.equiv c : Site R' R') = o' := match_center o o' m
  by_cases hs : m.sameGrid = true
  · have he := m.same_side hs
    subst R'
    have haxis (i : Fin 2) :
        axis (m.equiv y : Site R R) i = axis (patchTransport o o' m.sign y) i := by
      have h₁ := m.coordinate y i
      have h₂ := m.coordinate c i
      simp only [hs, ite_true, axis_val_vector, hc] at h₁ h₂
      change ((axis (m.equiv y : Site R R) i).val : ℤ) =
        m.sign i * (axis y.val i).val + m.shift i at h₁
      change ((axis o' i).val : ℤ) = m.sign i * (axis o i).val + m.shift i at h₂
      have h₃ := congrArg (fun a : ℤ => (a : ZMod R)) h₁
      have h₄ := congrArg (fun a : ℤ => (a : ZMod R)) h₂
      push_cast at h₃ h₄
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h₃ h₄
      rw [patchTransport_axis, centered_axis, Int.cast_mul, ZMod.coe_valMinAbs, axis_sub]
      linear_combination h₃ - h₄
    exact Prod.ext (haxis 0) (haxis 1)
  · have hs' : m.sameGrid = false := Bool.eq_false_of_not_eq_true hs
    have hsign := (m.cross hs').2
    have haxis (i : Fin 2) :
        axis (m.equiv y : Site R' R') i = axis (patchTransport o o' m.sign y) i := by
      have h₁ := m.coordinate y i
      have h₂ := m.coordinate c i
      have hm := m.margin o (Finset.mem_singleton_self o) i (.inl hs')
      have hm' : s + 1 ≤ (axis o i).val ∧ (axis o i).val + s + 2 ≤ R := by
        fin_cases i <;> simpa using hm
      have hd := axis_val_centered_delta o y i s
        ((mem_neighbourhood_singleton _ _ _).mp y.property) hm'.1 hm'.2
      simp only [hs', Bool.false_eq_true, ite_false, axis_val_vector, hc, hsign, one_mul]
        at h₁ h₂
      change (((axis (m.equiv y : Site R' R') i).val : ℤ) : ZMod R') =
        (((axis y.val i).val : ℤ) + m.shift i : ℤ) at h₁
      change (((axis o' i).val : ℤ) : ZMod R') =
        (((axis o i).val : ℤ) + m.shift i : ℤ) at h₂
      rw [hd] at h₁
      push_cast at h₁ h₂
      rw [ZMod.natCast_zmod_val] at h₁ h₂
      rw [patchTransport_axis, hsign i, one_mul]
      linear_combination h₁ - h₂
    exact Prod.ext (haxis 0) (haxis 1)

end SigmaModel.CompactLocalCentres

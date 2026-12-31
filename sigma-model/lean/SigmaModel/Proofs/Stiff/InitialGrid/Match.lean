module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Defs.Obs.Torus
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# The cross-grid translation match away from the cuts

For CompactInitialGrid (P2:L2993). Sites of a smaller square torus whose graph neighbourhood does
not reach the cuts are matched with the sites with the same coordinates on a larger torus.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactInitialGrid

variable {R R' : ℕ} [NeZero R] [NeZero R']

/-- The site with the same coordinates on another torus. -/
@[expose] def moveSite (R' : ℕ) (z : Site R R) : Site R' R' :=
  ((z.1.val : ZMod R'), (z.2.val : ZMod R'))

/-- The neighbourhood of radius `s` of the site stays away from the cuts. -/
@[expose] def Margin (s : ℕ) (x : Site R R) : Prop :=
  s + 1 ≤ x.1.val ∧ x.1.val + s + 2 ≤ R ∧ s + 1 ≤ x.2.val ∧ x.2.val + s + 2 ≤ R

omit [NeZero R'] in
theorem moveSite_injective (h : R ≤ R') :
    Function.Injective (moveSite R' : Site R R → Site R' R') := by
  intro a b hab
  have key (u v : ZMod R) (e : ((u.val : ℕ) : ZMod R') = (v.val : ZMod R')) : u = v := by
    have hu := ZMod.val_cast_of_lt (n := R') (a := u.val) (u.val_lt.trans_le h)
    have hv := ZMod.val_cast_of_lt (n := R') (a := v.val) (v.val_lt.trans_le h)
    exact ZMod.val_injective R (by rw [← hu, ← hv, e])
  exact Prod.ext (key _ _ (congrArg Prod.fst hab)) (key _ _ (congrArg Prod.snd hab))

theorem cast_add_of_range {S s a : ℕ} [NeZero S] (x : ZMod S) (d : ℤ)
    (h₁ : s + 1 ≤ x.val) (h₂ : x.val + s + 2 ≤ S) (hd : d.natAbs ≤ s) (ha : a = x.val) :
    (((x + (d : ZMod S)).val : ℕ) : ℤ) = a + d ∧ 1 ≤ (x + (d : ZMod S)).val ∧
      (x + (d : ZMod S)).val + 2 ≤ S := by
  subst ha
  have e : x + (d : ZMod S) = (((x.val : ℤ) + d : ℤ) : ZMod S) := by simp
  have hv : (((x + (d : ZMod S)).val : ℕ) : ℤ) = x.val + d := by
    rw [e, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact ⟨hv, by omega, by omega⟩

omit [NeZero R'] in
/-- A displacement shorter than the margin moves both copies in the same way. -/
theorem moveSite_add {s : ℕ} {x : Site R R} (hx : Margin s x) (d : Lattice)
    (hd : (d 0).natAbs + (d 1).natAbs ≤ s) :
    moveSite R' (x + (Periods.square R R).proj d) =
        moveSite R' x + (Periods.square R' R').proj d ∧
      (1 ≤ (x + (Periods.square R R).proj d).1.val ∧
        (x + (Periods.square R R).proj d).1.val + 2 ≤ R) ∧
      1 ≤ (x + (Periods.square R R).proj d).2.val ∧
        (x + (Periods.square R R).proj d).2.val + 2 ≤ R := by
  obtain ⟨a₁, a₂, b₁, b₂⟩ := hx
  have h₁ := cast_add_of_range x.1 (d 0) a₁ a₂ (by omega) rfl
  have h₂ := cast_add_of_range x.2 (d 1) b₁ b₂ (by omega) rfl
  refine ⟨?_, ⟨h₁.2.1, h₁.2.2⟩, h₂.2.1, h₂.2.2⟩
  have key (u : ZMod R) (k : ℤ) (h : (((u + (k : ZMod R)).val : ℕ) : ℤ) = u.val + k) :
      (((u + (k : ZMod R)).val : ℕ) : ZMod R') = (u.val : ZMod R') + (k : ZMod R') := by
    have := congrArg (Int.cast : ℤ → ZMod R') h
    push_cast at this
    exact this
  exact Prod.ext (key x.1 (d 0) h₁.1) (key x.2 (d 1) h₂.1)

theorem neighbourhood_move {s : ℕ} {A : Finset (Site R R)} (hA : ∀ x ∈ A, Margin s x) :
    neighbourhood (A.image (moveSite R')) s = (neighbourhood A s).image (moveSite R') := by
  ext z'
  simp only [neighbourhood, Finset.mem_filter_univ, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, hd⟩
    let d := (Periods.square R' R').lift (z' - moveSite R' x)
    have hdl : (d 0).natAbs + (d 1).natAbs ≤ s := by
      rw [Bg.PathGeometry.dist_comm] at hd
      exact le_of_eq_of_le (by rfl) ((Bg.PathGeometry.dist_comm _ _).le.trans hd)
    have hz : moveSite R' (x + (Periods.square R R).proj d) = z' := by
      rw [(moveSite_add (hA x hx) d hdl).1, (Periods.square R' R').proj_lift]
      abel
    refine ⟨x + (Periods.square R R).proj d, ⟨x, hx, ?_⟩, hz⟩
    rw [Bg.PathGeometry.dist_comm]
    refine (Bg.PathGeometry.dist_le_of_reduce x _ d ?_).trans hdl
    rw [add_sub_cancel_left]
    rfl
  · rintro ⟨z, ⟨x, hx, hd⟩, rfl⟩
    let d := (Periods.square R R).lift (z - x)
    have hdl : (d 0).natAbs + (d 1).natAbs ≤ s := by
      exact le_of_eq_of_le (by rfl) hd
    have hz : x + (Periods.square R R).proj d = z := by
      rw [(Periods.square R R).proj_lift]
      abel
    have h := (moveSite_add (R' := R') (hA x hx) d hdl).1
    rw [hz] at h
    refine ⟨moveSite R' x, ⟨x, hx, rfl⟩, ?_⟩
    rw [Bg.PathGeometry.dist_comm, h]
    refine (Bg.PathGeometry.dist_le_of_reduce _ _ d ?_).trans hdl
    rw [add_sub_cancel_left]
    rfl

/-- Coordinates away from the cut see their graph adjacency in the integers. -/
private theorem axis_adjacent {S : ℕ} [NeZero S] {a b : ℕ} (ha : 1 ≤ a) (ha' : a + 2 ≤ S)
    (hb : 1 ≤ b) (hb' : b + 2 ≤ S) :
    (((a : ZMod S) - b).valMinAbs.natAbs = 0 ↔ a = b) ∧
      (((a : ZMod S) - b).valMinAbs.natAbs = 1 ↔ a = b + 1 ∨ b = a + 1) := by
  have e : (a : ZMod S) - b = (((a : ℤ) - b : ℤ) : ZMod S) := by simp
  have hv : ((((a : ZMod S) - b).val : ℕ) : ℤ) = if b ≤ a then (a : ℤ) - b
      else (a : ℤ) - b + S := by
    rw [e, ZMod.val_intCast]
    split_ifs with h
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [ZMod.valMinAbs_natAbs_eq_min]
  split_ifs at hv <;> omega

theorem adjacent_move (h : R ≤ R') {y z : Site R R}
    (hy : (1 ≤ y.1.val ∧ y.1.val + 2 ≤ R) ∧ 1 ≤ y.2.val ∧ y.2.val + 2 ≤ R)
    (hz : (1 ≤ z.1.val ∧ z.1.val + 2 ≤ R) ∧ 1 ≤ z.2.val ∧ z.2.val + 2 ≤ R) :
    siteDist (moveSite R' y) (moveSite R' z) = 1 ↔ siteDist y z = 1 := by
  obtain ⟨⟨y₁, y₂⟩, y₃, y₄⟩ := hy
  obtain ⟨⟨z₁, z₂⟩, z₃, z₄⟩ := hz
  have a := axis_adjacent (S := R) y₁ y₂ z₁ z₂
  have b := axis_adjacent (S := R) y₃ y₄ z₃ z₄
  have a' := axis_adjacent (S := R') y₁ (y₂.trans h) z₁ (z₂.trans h)
  have b' := axis_adjacent (S := R') y₃ (y₄.trans h) z₃ (z₄.trans h)
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at a b
  unfold siteDist moveSite
  rw [Nat.add_eq_one_iff, Nat.add_eq_one_iff, a.1, a.2, b.1, b.2, a'.1, a'.2, b'.1, b'.2]

/-- The translation match from a smaller torus to a larger one, for changed sites whose
neighbourhoods stay away from the cuts. -/
theorem exists_crossMatch (h : R ≤ R') (A : Finset (Site R R)) (s : ℕ)
    (hA : ∀ x ∈ A, Margin s x) :
    ∃ m : Match A (A.image (moveSite R')) s, m.sameGrid = false ∧
      ∀ z : neighbourhood A s, (m.equiv z : Site R' R') = moveSite R' (z : Site R R) := by
  have hN := neighbourhood_move (R' := R') hA
  have hinj := moveSite_injective (R := R) h
  let f : neighbourhood A s → neighbourhood (A.image (moveSite R')) s := fun z =>
    ⟨moveSite R' z.1, hN ▸ Finset.mem_image_of_mem _ z.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      exact Subtype.ext (hinj (congrArg Subtype.val e))
    · rintro ⟨y, hy⟩
      rw [hN] at hy
      obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hy
      exact ⟨⟨z, hz⟩, Subtype.ext e⟩
  have inner (z : neighbourhood A s) :
      (1 ≤ (z : Site R R).1.val ∧ (z : Site R R).1.val + 2 ≤ R) ∧
        1 ≤ (z : Site R R).2.val ∧ (z : Site R R).2.val + 2 ≤ R := by
    obtain ⟨z, hz⟩ := z
    simp only [neighbourhood, Finset.mem_filter_univ] at hz
    obtain ⟨x, hx, hd⟩ := hz
    let d := (Periods.square R R).lift (z - x)
    have hdl : (d 0).natAbs + (d 1).natAbs ≤ s := le_of_eq_of_le (by rfl) hd
    have he : x + (Periods.square R R).proj d = z := by
      rw [(Periods.square R R).proj_lift]
      abel
    have := (moveSite_add (R' := R') (hA x hx) d hdl).2
    rwa [he] at this
  refine ⟨
    { equiv := Equiv.ofBijective f hf
      changed := fun z => ?_
      adjacency := fun y z => ?_
      sign := fun _ => 1
      shift := fun _ => 0
      sign_ok := fun _ => Or.inl rfl
      sameGrid := false
      same_side := by simp
      cross := fun _ => ⟨h, fun _ => rfl⟩
      coordinate := fun z => ?_
      margin := fun x hx j _ => ?_
      target_margin := fun _ _ _ e => by simp at e }, rfl, fun _ => rfl⟩
  · change z.1 ∈ A ↔ moveSite R' z.1 ∈ A.image (moveSite R')
    exact (hinj.mem_finset_image).symm
  · exact adjacent_move h (inner y) (inner z)
  · dsimp only
    intro j
    have key (u : ZMod R) :
        ((((u.val : ℕ) : ZMod R').val : ℤ) : ZMod R') = ((1 * (u.val : ℤ) + 0 : ℤ) : ZMod R') := by
      simp
    fin_cases j
    · exact key _
    · exact key _
  · obtain ⟨a, b, c, d⟩ := hA x hx
    fin_cases j
    · exact ⟨a, b⟩
    · exact ⟨c, d⟩

end SigmaModel.CompactInitialGrid

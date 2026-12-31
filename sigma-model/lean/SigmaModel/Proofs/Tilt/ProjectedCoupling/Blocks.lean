module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Defs.Tilt.Paths
public import SigmaModel.Proofs.Tilt.PathBoxes.Children
import SigmaModel.Proofs.Tilt.PathGain.Ancestors
import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# Blocks and descendants on the reference grids

Support for `TiltProjectedCoupling` (P2:L5622–5655): the children of a block with their
translation invariant weights, the offsets of the descendants of a placed site, and the
bump averages `Q^m` of L5653 one level at a time.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid}

noncomputable section

/-- The child of a block with position `e`. -/
@[expose] def child (l : Fin s.J) (Y : (s.grid hs true l).Y) (e : Fin s.L × Fin s.L) :
    (s.grid hs true l).X :=
  (((s.L * Y.1.val + e.1.val : ℕ) : ZMod (s.grid hs true l).fine),
    ((s.L * Y.2.val + e.2.val : ℕ) : ZMod (s.grid hs true l).fine))

private theorem fine_eq (l : Fin s.J) :
    (s.grid hs true l).fine = s.L * (s.grid hs true l).coarse :=
  PathBoxes.sideAt_step s l

private theorem coordinate_lt {L c y e : ℕ} (hy : y < c) (he : e < L) : L * y + e < L * c :=
  calc L * y + e < L * y + L := Nat.add_lt_add_left he _
    _ = L * (y + 1) := by ring
    _ ≤ L * c := Nat.mul_le_mul_left _ hy

private theorem val_child_coordinate (l : Fin s.J) (y : ZMod (s.grid hs true l).coarse)
    (e : Fin s.L) :
    ((s.L * y.val + e.val : ℕ) : ZMod (s.grid hs true l).fine).val = s.L * y.val + e.val := by
  refine ZMod.val_natCast_of_lt ?_
  rw [fine_eq l]
  exact coordinate_lt (ZMod.val_lt y) e.isLt

theorem index_child (l : Fin s.J) (Y : (s.grid hs true l).Y) (e : Fin s.L × Fin s.L) :
    (s.grid hs true l).index (child l Y e) = Y := by
  have hL : 0 < s.L := Nat.lt_of_lt_of_le Nat.two_pos hs.2.1
  have h : ∀ (y : ZMod (s.grid hs true l).coarse) (e : Fin s.L),
      (((((s.L * y.val + e.val : ℕ) : ZMod (s.grid hs true l).fine)).val / s.L : ℕ) :
        ZMod (s.grid hs true l).coarse) = y := by
    intro y e
    rw [val_child_coordinate, Nat.mul_add_div hL, Nat.div_eq_of_lt e.isLt, add_zero,
      ZMod.natCast_zmod_val]
  rw [PathBoxes.index_reference]
  exact Prod.ext (h Y.1 e.1) (h Y.2 e.2)

theorem child_injective (l : Fin s.J) (Y : (s.grid hs true l).Y) :
    Function.Injective (child l Y) := by
  intro e e' h
  have h1 := congrArg (fun x : (s.grid hs true l).X => x.1.val) h
  have h2 := congrArg (fun x : (s.grid hs true l).X => x.2.val) h
  simp only [child, val_child_coordinate] at h1 h2
  exact Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Fin.ext (Nat.add_left_cancel h2))

theorem eq_child_of_index (l : Fin s.J) (Y : (s.grid hs true l).Y) (x : (s.grid hs true l).X)
    (h : (s.grid hs true l).index x = Y) : ∃ e, x = child l Y e := by
  have hL : 0 < s.L := Nat.lt_of_lt_of_le Nat.two_pos hs.2.1
  have key : ∀ (a : ZMod (s.grid hs true l).fine) (y : ZMod (s.grid hs true l).coarse),
      ((a.val / s.L : ℕ) : ZMod (s.grid hs true l).coarse) = y →
      a = ((s.L * y.val + a.val % s.L : ℕ) : ZMod (s.grid hs true l).fine) := by
    intro a y hy
    have hlt : a.val / s.L < (s.grid hs true l).coarse :=
      Nat.div_lt_of_lt_mul ((ZMod.val_lt a).trans_eq (fine_eq l))
    have hv : y.val = a.val / s.L := by rw [← hy, ZMod.val_natCast_of_lt hlt]
    rw [hv, Nat.div_add_mod, ZMod.natCast_zmod_val]
  rw [PathBoxes.index_reference] at h
  refine ⟨(⟨x.1.val % s.L, Nat.mod_lt _ hL⟩, ⟨x.2.val % s.L, Nat.mod_lt _ hL⟩), ?_⟩
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

private def bumpAt (φ : ℝ → ℝ) (L k : ℕ) : ℝ := φ (((k : ℝ) - ((L : ℝ) - 1) / 2) / L)

/-- The weight of a child, the same in every block. -/
@[expose] def weight (s : Schedule) (φ : ℝ → ℝ) (e : Fin s.L × Fin s.L) : ℝ :=
  φ (((e.1.val : ℝ) - ((s.L : ℝ) - 1) / 2) / s.L) *
      φ (((e.2.val : ℝ) - ((s.L : ℝ) - 1) / 2) / s.L) /
    ∑ e' : Fin s.L × Fin s.L, φ (((e'.1.val : ℝ) - ((s.L : ℝ) - 1) / 2) / s.L) *
      φ (((e'.2.val : ℝ) - ((s.L : ℝ) - 1) / 2) / s.L)

private theorem filter_index (l : Fin s.J) (Y : (s.grid hs true l).Y) :
    (Finset.univ.filter fun x => (s.grid hs true l).index x = Y) =
      Finset.univ.image (child l Y) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨e, he⟩ := eq_child_of_index l Y x h
    exact ⟨e, he.symm⟩
  · rintro ⟨e, rfl⟩
    exact index_child l Y e

private theorem raw_child (φ : ℝ → ℝ) (l : Fin s.J) (Y : (s.grid hs true l).Y)
    (e : Fin s.L × Fin s.L) :
    (s.grid hs true l).raw φ Y (child l Y e) =
      bumpAt φ s.L e.1.val * bumpAt φ s.L e.2.val := by
  have hr : (s.grid hs true l).remainder = 0 :=
    Nat.sub_eq_zero_of_le (fine_eq l).le
  have hc : ∀ (y : ZMod (s.grid hs true l).coarse) (k : Fin s.L),
      (s.grid hs true l).coord y.val
          ((((s.L * y.val + k.val : ℕ) : ZMod (s.grid hs true l).fine)).val) =
        ((k.val : ℝ) - ((s.L : ℝ) - 1) / 2) / s.L := by
    intro y k
    rw [val_child_coordinate]
    have hw : (s.grid hs true l).width y.val = s.L := by
      unfold Grid.width
      rw [hr, ite_eq_right (Nat.not_lt_zero _), add_zero]
      rfl
    have ha : axisStart (s.grid hs true l).L (s.grid hs true l).remainder y.val =
        s.L * y.val := by
      unfold axisStart
      rw [hr, Nat.min_zero, add_zero]
      rfl
    unfold Grid.coord
    rw [hw, ha, Nat.cast_add]
    congr 1
    ring
  unfold Grid.raw
  rw [ite_eq_left (index_child l Y e)]
  exact congrArg₂ (· * ·) (congrArg φ (hc Y.1 e.1)) (congrArg φ (hc Y.2 e.2))

theorem Q_eq_zero (φ : ℝ → ℝ) (l : Fin s.J) (Y : (s.grid hs true l).Y)
    (x : (s.grid hs true l).X) (h : (s.grid hs true l).index x ≠ Y) :
    (s.grid hs true l).Q φ Y x = 0 := by
  unfold Grid.Q Grid.raw
  rw [ite_eq_right h, zero_div]

theorem Q_child (φ : ℝ → ℝ) (l : Fin s.J) (Y : (s.grid hs true l).Y)
    (e : Fin s.L × Fin s.L) :
    (s.grid hs true l).Q φ Y (child l Y e) = weight s φ e := by
  have hsum : (∑ x, (s.grid hs true l).raw φ Y x) =
      ∑ e : Fin s.L × Fin s.L, bumpAt φ s.L e.1.val * bumpAt φ s.L e.2.val := by
    rw [← Finset.sum_filter_of_ne (p := fun x => (s.grid hs true l).index x = Y),
      filter_index, Finset.sum_image (child_injective l Y).injOn]
    · exact Finset.sum_congr rfl fun e _ => raw_child φ l Y e
    · intro x _ hx
      by_contra h
      exact hx (by unfold Grid.raw; rw [ite_eq_right h])
  unfold Grid.Q
  rw [raw_child, hsum]
  rfl

/-- A block average is the average over the positions of the children. -/
theorem sum_Q_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : ℝ → ℝ) (l : Fin s.J)
    (Y : (s.grid hs true l).Y) (f : (s.grid hs true l).X → E) :
    ∑ x, (s.grid hs true l).Q φ Y x • f x = ∑ e, weight s φ e • f (child l Y e) := by
  rw [← Finset.sum_filter_of_ne (p := fun x => (s.grid hs true l).index x = Y),
    filter_index, Finset.sum_image (child_injective l Y).injOn]
  · exact Finset.sum_congr rfl fun e _ => by rw [Q_child]
  · intro x _ hx
    by_contra h
    exact hx (by rw [Q_eq_zero φ l Y x h, zero_smul])

theorem weight_nonneg {φ : ℝ → ℝ} (hφ : IsBump φ) (e : Fin s.L × Fin s.L) :
    0 ≤ weight s φ e :=
  div_nonneg (mul_nonneg (hφ.nonneg _) (hφ.nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hφ.nonneg _) (hφ.nonneg _))

theorem sum_weight {φ : ℝ → ℝ} (hφ : IsBump φ) (l : Fin s.J) (hg : (s.grid hs true l).Legal)
    (hL : 10 ≤ s.L) : ∑ e, weight s φ e = 1 := by
  have Y : (s.grid hs true l).Y := (0, 0)
  have h := sum_Q_smul (hs := hs) (E := ℝ) φ l Y (fun _ => 1)
  simp only [smul_eq_mul, mul_one] at h
  rw [← h]
  exact CompactGridFacts.Q_sum hφ hg hL Y

/-! ## Offsets of descendants -/

/-- The offset of a child. -/
@[expose] def childOffset {L : ℕ} (a : Site 0 0) (e : Fin L × Fin L) : Site 0 0 :=
  ((((L : ℤ) * a.1.valMinAbs + e.1.val : ℤ) : ZMod 0),
    (((L : ℤ) * a.2.valMinAbs + e.2.val : ℤ) : ZMod 0))

theorem child_placed (l : Fin s.J) (x : s.LevelSite true (Fin.last s.J)) (a : Site 0 0)
    (e : Fin s.L × Fin s.L) (j : ℕ) :
    child (hs := hs) l (placed s.L j x a : (s.grid hs true l).Y) e =
      (placed s.L (j + 1) x (childOffset a e) : (s.grid hs true l).X) := by
  have key : ∀ (X : ℕ) (b : ℤ) (k : Fin s.L),
      ((s.L * (((s.L ^ j * X : ℕ) : ZMod (s.grid hs true l).coarse) +
            (b : ZMod (s.grid hs true l).coarse)).val + k.val : ℕ) :
          ZMod (s.grid hs true l).fine) =
        ((s.L ^ (j + 1) * X : ℕ) : ZMod (s.grid hs true l).fine) +
          (((s.L : ℤ) * b + k.val : ℤ) : ZMod (s.grid hs true l).fine) := by
    intro X b k
    obtain ⟨v, hv⟩ : ∃ v, v = (((s.L ^ j * X : ℕ) : ZMod (s.grid hs true l).coarse) +
        (b : ZMod (s.grid hs true l).coarse)).val := ⟨_, rfl⟩
    have hdvd : ((s.grid hs true l).coarse : ℤ) ∣ ((v : ℤ) - ((s.L ^ j * X : ℕ) + b)) := by
      have h : (((s.L ^ j * X : ℕ) + b : ℤ) : ZMod (s.grid hs true l).coarse) =
          ((v : ℤ) : ZMod (s.grid hs true l).coarse) := by
        rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, hv, ZMod.natCast_zmod_val]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    have h : ((((s.L ^ (j + 1) * X : ℕ) : ℤ) + ((s.L : ℤ) * b + k.val) : ℤ) :
          ZMod (s.grid hs true l).fine) =
        (((s.L * v + k.val : ℕ) : ℤ) : ZMod (s.grid hs true l).fine) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_
      have e1 : ((s.L * v + k.val : ℕ) : ℤ) -
            (((s.L ^ (j + 1) * X : ℕ) : ℤ) + ((s.L : ℤ) * b + k.val)) =
          (s.L : ℤ) * ((v : ℤ) - ((s.L ^ j * X : ℕ) + b)) := by
        push_cast
        ring
      rw [e1, fine_eq l, Nat.cast_mul]
      exact mul_dvd_mul_left _ hdvd
    rw [← hv]
    simpa only [Int.cast_add, Int.cast_natCast] using h.symm
  unfold child placed childOffset
  exact Prod.ext (key _ _ _) (key _ _ _)

/-- The offsets of the descendants `d` levels below the site with offset `a₀`. -/
@[expose] def desc (L : ℕ) (a₀ : Site 0 0) : ℕ → Finset (Site 0 0)
  | 0 => {a₀}
  | d + 1 => (desc L a₀ d ×ˢ (Finset.univ : Finset (Fin L × Fin L))).image
      fun p => childOffset p.1 p.2

theorem childOffset_mem {L d : ℕ} {a₀ a : Site 0 0} (ha : a ∈ desc L a₀ d) (e : Fin L × Fin L) :
    childOffset a e ∈ desc L a₀ (d + 1) :=
  Finset.mem_image.mpr ⟨(a, e), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩

theorem mem_desc_succ {L d : ℕ} {a₀ b : Site 0 0} (hb : b ∈ desc L a₀ (d + 1)) :
    ∃ a ∈ desc L a₀ d, ∃ e : Fin L × Fin L, b = childOffset a e := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, rfl⟩

theorem desc_nonempty {L : ℕ} (hL : 0 < L) (a₀ : Site 0 0) (d : ℕ) :
    (desc L a₀ d).Nonempty := by
  induction d with
  | zero => exact Finset.singleton_nonempty _
  | succ d ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨_, childOffset_mem ha (⟨0, hL⟩, ⟨0, hL⟩)⟩

/-- The radius of the descendants. -/
@[expose] def radius (L d₀ d : ℕ) : ℕ := pathRadius L 0 0 d₀ 0 d

theorem radius_succ (L d₀ d : ℕ) : radius L d₀ (d + 1) = L * (radius L d₀ d + 1) := by
  unfold radius
  rw [PathBoxes.pathRadius_succ L 0 0 d₀ (Nat.zero_le d), Nat.zero_mul, Nat.add_zero]

theorem radius_mono {L : ℕ} (hL : 0 < L) (d₀ : ℕ) : Monotone (radius L d₀) := by
  refine monotone_nat_of_le_succ fun d => ?_
  rw [radius_succ]
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hL)

theorem offsetBox_mono {M N : ℕ} (h : M ≤ N) : offsetBox M ⊆ offsetBox N := by
  intro a ha
  have h1 := (PathBoxes.mem_offsetBox_iff M a.1 a.2).mp ha
  have h' : (M : ℤ) ≤ N := by exact_mod_cast h
  refine (PathBoxes.mem_offsetBox_iff N a.1 a.2).mpr ?_
  exact ⟨⟨(neg_le_neg h').trans h1.1.1, h1.1.2.trans h'⟩,
    ⟨(neg_le_neg h').trans h1.2.1, h1.2.2.trans h'⟩⟩

theorem desc_subset {L d₀ : ℕ} {a₀ : Site 0 0} (h : a₀ ∈ offsetBox d₀) (d : ℕ) :
    desc L a₀ d ⊆ offsetBox (radius L d₀ d) := by
  induction d with
  | zero => exact Finset.singleton_subset_iff.mpr h
  | succ d ih =>
    intro b hb
    obtain ⟨a, ha, e, rfl⟩ := mem_desc_succ hb
    have h1 := (PathBoxes.mem_offsetBox_iff _ a.1 a.2).mp (ih ha)
    have key : ∀ (c : ℤ) (k : Fin L), (-(radius L d₀ d : ℤ) ≤ c ∧ c ≤ radius L d₀ d) →
        -(radius L d₀ (d + 1) : ℤ) ≤ (L : ℤ) * c + k.val ∧
          (L : ℤ) * c + k.val ≤ radius L d₀ (d + 1) := by
      intro c k hc
      have hk : (k.val : ℤ) ≤ L := by exact_mod_cast k.isLt.le
      have hk0 : (0 : ℤ) ≤ k.val := Int.natCast_nonneg _
      have hL0 : (0 : ℤ) ≤ L := Int.natCast_nonneg _
      have h2 := mul_le_mul_of_nonneg_left hc.1 hL0
      have h3 := mul_le_mul_of_nonneg_left hc.2 hL0
      rw [radius_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    exact (PathBoxes.mem_offsetBox_iff _ _ _).mpr ⟨key _ _ h1.1, key _ _ h1.2⟩

/-! ## Bump averages one level at a time -/

section average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℝ → ℝ)

theorem bumpAverage_self (i : Fin (s.J+1)) (f : s.LevelSite true i → E)
    (y : s.LevelSite true i) : Cal.bumpAverage s hs true φ i i f y = f y := by
  classical
  have := s.levelNeZero hs true i
  have ha : ∀ x : s.LevelSite true i, Cal.ancestor s true i i x = x := by
    intro x
    rw [TiltPathGain.ancestor_reference s i i le_rfl, Nat.sub_self, pow_zero, Nat.div_one,
      Nat.div_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hw : ∀ x, Cal.bumpWeight s hs true φ i i y x = if x = y then 1 else 0 := by
    intro x
    have he : (Finset.univ.filter fun k : Fin s.J => i.val ≤ k.val ∧ k.val < i.val) = ∅ :=
      Finset.filter_false_of_mem fun k _ h => Nat.lt_irrefl _ (h.1.trans_lt h.2)
    unfold Cal.bumpWeight
    rw [ha, he, Finset.prod_empty]
  unfold Cal.bumpAverage
  simp only [hw, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem ancestor_succ (i : Fin (s.J+1)) (l : Fin s.J) (hil : i ≤ l.castSucc)
    (x : s.LevelSite true i) :
    Cal.ancestor s true i l.succ x =
      (s.grid hs true l).index (Cal.ancestor s true i l.castSucc x) := by
  have := s.levelNeZero hs true i
  have := s.levelNeZero hs true l.castSucc
  have hil' : i.val ≤ l.val := hil
  have hl := l.isLt
  have hL : 0 < s.L := Nat.lt_of_lt_of_le Nat.two_pos hs.2.1
  have hside : s.sideAt true i = s.L ^ (l.val - i.val) * s.sideAt true l.val := by
    have e : s.J - i.val = (l.val - i.val) + (s.J - l.val) := by omega
    simp only [Schedule.sideAt, ite_true, referenceSide]
    rw [e, pow_add]
    ring
  have key : ∀ a : ZMod (s.sideAt true i.val),
      ((a.val / s.L ^ (l.val - i.val) : ℕ) : ZMod (s.sideAt true l.val)).val =
        a.val / s.L ^ (l.val - i.val) := by
    intro a
    exact ZMod.val_natCast_of_lt
      (Nat.div_lt_of_lt_mul ((ZMod.val_lt a).trans_eq hside))
  refine Eq.trans ?_ (PathBoxes.index_reference s hs l _).symm
  rw [TiltPathGain.ancestor_reference s i l.succ (hil.trans (Nat.le_succ _)),
    TiltPathGain.ancestor_reference s i l.castSucc hil]
  have e : l.succ.val - i.val = (l.val - i.val) + 1 := by
    rw [Fin.val_succ]
    omega
  have h1 : ∀ a : ZMod (s.sideAt true i.val), a.val / s.L ^ (l.succ.val - i.val) =
      (((a.val / s.L ^ (l.val - i.val) : ℕ) : ZMod (s.sideAt true l.val)).val) / s.L := by
    intro a
    rw [key, e, pow_succ, Nat.div_div_eq_div_mul]
  exact Prod.ext (congrArg Nat.cast (h1 x.1)) (congrArg Nat.cast (h1 x.2))

theorem bumpAverage_succ (i : Fin (s.J+1)) (l : Fin s.J) (hil : i ≤ l.castSucc)
    (f : s.LevelSite true i → E) (Y : s.LevelSite true l.succ) :
    Cal.bumpAverage s hs true φ i l.succ f Y =
      ∑ y : (s.grid hs true l).X, (s.grid hs true l).Q φ Y y •
        Cal.bumpAverage s hs true φ i l.castSucc f y := by
  classical
  have := s.levelNeZero hs true i
  have hweight : ∀ x, Cal.bumpWeight s hs true φ i l.succ Y x =
      ∑ y : (s.grid hs true l).X, (s.grid hs true l).Q φ Y y *
        Cal.bumpWeight s hs true φ i l.castSucc y x := by
    intro x
    obtain ⟨z, hz⟩ : ∃ z : (s.grid hs true l).X, z = Cal.ancestor s true i l.castSucc x :=
      ⟨_, rfl⟩
    have hprod : (Finset.univ.filter fun k : Fin s.J => i.val ≤ k.val ∧ k.val < l.succ.val) =
        insert l (Finset.univ.filter fun k : Fin s.J =>
          i.val ≤ k.val ∧ k.val < l.castSucc.val) := by
      ext k
      have hil' : i.val ≤ l.val := hil
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnot : l ∉ Finset.univ.filter fun k : Fin s.J =>
        i.val ≤ k.val ∧ k.val < l.castSucc.val := by
      simp
    have hr : (∑ y : (s.grid hs true l).X, (s.grid hs true l).Q φ Y y *
          Cal.bumpWeight s hs true φ i l.castSucc y x) =
        (s.grid hs true l).Q φ Y z *
          Cal.bumpWeight s hs true φ i l.castSucc z x := by
      refine Finset.sum_eq_single z (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h
      have h0 : Cal.bumpWeight s hs true φ i l.castSucc y x = 0 := by
        unfold Cal.bumpWeight
        exact ite_eq_right fun h => hy (h.symm.trans hz.symm)
      rw [h0, mul_zero]
    rw [hr]
    have hsucc : Cal.ancestor s true i l.succ x = (s.grid hs true l).index z := by
      rw [hz]
      exact ancestor_succ i l hil x
    have h1 : Cal.bumpWeight s hs true φ i l.castSucc z x =
        ∏ k ∈ (Finset.univ.filter fun k : Fin s.J => i.val ≤ k.val ∧ k.val < l.castSucc.val),
          (s.grid hs true k).Q φ (Cal.ancestor s true i k.succ x)
            (Cal.ancestor s true i k.castSucc x) := by
      unfold Cal.bumpWeight
      exact ite_eq_left hz.symm
    by_cases h : (s.grid hs true l).index z = Y
    · have h2 : Cal.bumpWeight s hs true φ i l.succ Y x =
          (s.grid hs true l).Q φ (Cal.ancestor s true i l.succ x)
              (Cal.ancestor s true i l.castSucc x) *
            Cal.bumpWeight s hs true φ i l.castSucc z x := by
        rw [h1]
        unfold Cal.bumpWeight
        rw [ite_eq_left (hsucc.trans h), hprod, Finset.prod_insert hnot]
      rw [h2, ← hz]
      exact congrArg (fun w => (s.grid hs true l).Q φ w z *
        Cal.bumpWeight s hs true φ i l.castSucc z x) (hsucc.trans h)
    · rw [Q_eq_zero φ l Y z h, zero_mul]
      unfold Cal.bumpWeight
      exact ite_eq_right fun hc => h (hsucc.symm.trans hc)
  change (∑ x, Cal.bumpWeight s hs true φ i l.succ Y x • f x) =
    ∑ y : (s.grid hs true l).X, (s.grid hs true l).Q φ Y y •
      ∑ x, Cal.bumpWeight s hs true φ i l.castSucc y x • f x
  simp only [hweight, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem bumpAverage_bottom (l : Fin s.J) (j : Fin (s.J+1)) (hj : l.succ ≤ j)
    (f : s.LevelSite true l.castSucc → E) (Y : s.LevelSite true j) :
    Cal.bumpAverage s hs true φ l.castSucc j f Y =
      Cal.bumpAverage s hs true φ l.succ j
        (fun y => ∑ z : (s.grid hs true l).X, (s.grid hs true l).Q φ y z • f z) Y := by
  induction j using Fin.induction with
  | zero => exact absurd hj (by simp)
  | succ m ih =>
    by_cases hm : l = m
    · subst hm
      rw [bumpAverage_self, bumpAverage_succ φ l.castSucc l le_rfl]
      exact Finset.sum_congr rfl fun z _ =>
        congrArg (fun w => (s.grid hs true l).Q φ Y z • w)
          (bumpAverage_self (hs := hs) φ l.castSucc f z)
    · have hlm : l.val < m.val := by
        have h1 : l.val + 1 ≤ m.val + 1 := hj
        have h2 : l.val ≠ m.val := fun h => hm (Fin.ext h)
        omega
      have h1 : l.succ ≤ m.castSucc := hlm
      have h0 : l.castSucc ≤ m.castSucc := le_of_lt hlm
      rw [bumpAverage_succ φ l.castSucc m h0, bumpAverage_succ φ l.succ m h1]
      exact Finset.sum_congr rfl fun y _ =>
        congrArg (fun w => (s.grid hs true m).Q φ Y y • w) (ih h1 y)

theorem bumpAverage_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (i j : Fin (s.J+1)) (f : s.LevelSite true i → E) (y : s.LevelSite true j) :
    Cal.bumpAverage s hs true φ i j (fun x => T (f x)) y =
      T (Cal.bumpAverage s hs true φ i j f y) := by
  unfold Cal.bumpAverage
  simp only [map_sum, map_smul]

theorem bumpAverage_sub (i j : Fin (s.J+1)) (f g : s.LevelSite true i → E)
    (y : s.LevelSite true j) :
    Cal.bumpAverage s hs true φ i j (fun x => f x - g x) y =
      Cal.bumpAverage s hs true φ i j f y - Cal.bumpAverage s hs true φ i j g y := by
  unfold Cal.bumpAverage
  simp only [smul_sub, Finset.sum_sub_distrib]

end average

end

end SigmaModel.TiltProjectedCoupling

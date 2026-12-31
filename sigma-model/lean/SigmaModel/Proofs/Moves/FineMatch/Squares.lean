module

public import SigmaModel.Proofs.Ends.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Squares under matches (P2:L973–978, L1726, L1769)

Shared lemmas for the targets about the local moves.

* A match `m` acts on integer offsets by its signs: if `w = u + v` with `u` at distance `t` from the
  changed set and `t + |v|₁ ≤ S`, then `m w = m u + turn m.sign v` (`match_apply_add`).
* Hence squares (`match_mem_ball_iff`, `matchBall`), bonds (`match_bond`) and distances
  (`match_siteDist`) correspond.
* The same holds on the fine sites under `P.GridOffsets` (`fine_apply_add`, `fine_mem_ball_iff`,
  `fineBall`, `fine_bond`, `fine_siteDist`), also across the cut of an unchanged axis.
-/

public section

namespace SigmaModel.FineMatch

open SigmaModel.Compact SigmaModel.Bg.PathGeometry

/-! ## Integer offsets on a torus -/

/-- The site offset given by a pair of integers. -/
@[expose] def offs (R : ℕ) (v : ℤ × ℤ) : Site R R := ((v.1 : ZMod R), (v.2 : ZMod R))

/-- The offset after the signs of a match. -/
@[expose] def turn (σ : Fin 2 → ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (σ 0 * v.1, σ 1 * v.2)

/-- The unit offsets. -/
@[expose] def unit (i : Fin 2) : ℤ × ℤ := ![(1, 0), (0, 1)] i

theorem offs_zero (R : ℕ) : offs R 0 = 0 := by
  apply Prod.ext <;> simp [offs]

theorem offs_add (R : ℕ) (v w : ℤ × ℤ) : offs R (v + w) = offs R v + offs R w := by
  apply Prod.ext <;> simp [offs]

theorem offs_neg (R : ℕ) (v : ℤ × ℤ) : offs R (-v) = -offs R v := by
  apply Prod.ext <;> simp [offs]

theorem offs_unit (R : ℕ) (i : Fin 2) : offs R (unit i) = step R R i := by
  fin_cases i <;> simp [offs, unit, step]

theorem turn_zero (σ : Fin 2 → ℤ) : turn σ 0 = 0 := by simp [turn, Prod.ext_iff]

theorem turn_add (σ : Fin 2 → ℤ) (v w : ℤ × ℤ) : turn σ (v + w) = turn σ v + turn σ w := by
  simp [turn, mul_add]

theorem turn_neg (σ : Fin 2 → ℤ) (v : ℤ × ℤ) : turn σ (-v) = -turn σ v := by
  simp [turn]

section Signs

variable {σ : Fin 2 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
include hσ

theorem turn_turn (v : ℤ × ℤ) : turn σ (turn σ v) = v := by
  rcases hσ 0 with h0 | h0 <;> rcases hσ 1 with h1 | h1 <;> simp [turn, h0, h1]

theorem natAbs_turn_fst (v : ℤ × ℤ) : (turn σ v).1.natAbs = v.1.natAbs := by
  rcases hσ 0 with h | h <;> simp [turn, h]

theorem natAbs_turn_snd (v : ℤ × ℤ) : (turn σ v).2.natAbs = v.2.natAbs := by
  rcases hσ 1 with h | h <;> simp [turn, h]

end Signs

/-- A small integer is its own shortest representative, up to the sign at half the period. -/
theorem natAbs_valMinAbs_intCast {R : ℕ} [NeZero R] (k : ℤ) (h : 2 * k.natAbs ≤ R) :
    ((k : ZMod R).valMinAbs).natAbs = k.natAbs := by
  refine le_antisymm ?_ ?_
  · exact ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  · exact ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _).symm (by omega)

theorem natAbs_valMinAbs_intCast_le {R : ℕ} [NeZero R] (k : ℤ) :
    ((k : ZMod R).valMinAbs).natAbs ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

theorem siteDist_add_offs_le {R : ℕ} [NeZero R] (y : Site R R) (v : ℤ × ℤ) :
    siteDist (y + offs R v) y ≤ v.1.natAbs + v.2.natAbs := by
  simp only [siteDist, offs, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  exact Nat.add_le_add (natAbs_valMinAbs_intCast_le _) (natAbs_valMinAbs_intCast_le _)

theorem siteDist_add_offs {R : ℕ} [NeZero R] (y : Site R R) (v : ℤ × ℤ)
    (h1 : 2 * v.1.natAbs ≤ R) (h2 : 2 * v.2.natAbs ≤ R) :
    siteDist (y + offs R v) y = v.1.natAbs + v.2.natAbs := by
  simp only [siteDist, offs, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  rw [natAbs_valMinAbs_intCast _ h1, natAbs_valMinAbs_intCast _ h2]

/-- Every site is an offset of every other one, with the graph distance as its length. -/
theorem exists_offs {R : ℕ} [NeZero R] (x y : Site R R) :
    ∃ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs = siteDist x y ∧ 2 * v.1.natAbs ≤ R ∧
      2 * v.2.natAbs ≤ R ∧ x = y + offs R v := by
  refine ⟨((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs), rfl, ?_, ?_, ?_⟩
  · have := ZMod.natAbs_valMinAbs_le (x.1 - y.1)
    dsimp only
    omega
  · have := ZMod.natAbs_valMinAbs_le (x.2 - y.2)
    dsimp only
    omega
  · apply Prod.ext <;> simp [offs]

theorem mem_ball_iff_offs {R : ℕ} (x y : Site R R) (r : ℕ) :
    x ∈ ball y r ↔ ∃ v : ℤ × ℤ, v.1.natAbs ≤ r ∧ v.2.natAbs ≤ r ∧ x = y + offs R v := by
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, he⟩
    refine ⟨((k.1 : ℤ) - r, (k.2 : ℤ) - r), by dsimp only; omega, by dsimp only; omega, ?_⟩
    rw [← he]
    apply Prod.ext <;>
      simp only [offs, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  · rintro ⟨v, h1, h2, he⟩
    refine ⟨((v.1 + r).toNat, (v.2 + r).toNat), ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    have hc (a : ℤ) (ha : a.natAbs ≤ r) : (((a + r).toNat : ℕ) : ZMod R) = (a : ZMod R) + r := by
      have h : (((a + r).toNat : ℕ) : ℤ) = a + r := Int.toNat_of_nonneg (by omega)
      have h' := congrArg (fun t : ℤ => (t : ZMod R)) h
      simpa only [Int.cast_natCast, Int.cast_add] using h'
    rw [he]
    apply Prod.ext <;>
      simp only [offs, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    · rw [hc _ h1]; ring
    · rw [hc _ h2]; ring

theorem mem_nbhd_add_offs {R : ℕ} [NeZero R] {A : Finset (Site R R)} {t : ℕ} {u : Site R R}
    (hu : u ∈ neighbourhood A t) (v : ℤ × ℤ) {s : ℕ} (h : t + v.1.natAbs + v.2.natAbs ≤ s) :
    u + offs R v ∈ neighbourhood A s := by
  have h' := nbhd_of_dist hu (siteDist_add_offs_le u v)
  exact nbhd_mono (by omega) h'

theorem mem_nbhd_of_mem_ball {R : ℕ} [NeZero R] {A : Finset (Site R R)} {t r s : ℕ}
    {x y : Site R R} (hy : y ∈ neighbourhood A t) (hx : x ∈ ball y r) (h : t + 2 * r ≤ s) :
    x ∈ neighbourhood A s := by
  obtain ⟨v, h1, h2, rfl⟩ := (mem_ball_iff_offs _ _ _).mp hx
  exact mem_nbhd_add_offs hy v (by omega)

/-! ## Squares under a match -/

private theorem val_add_int {R : ℕ} [NeZero R] (a : ZMod R) (k : ℤ) (h0 : 0 ≤ (a.val : ℤ) + k)
    (h1 : (a.val : ℤ) + k < R) : (((a + (k : ZMod R)).val : ℕ) : ℤ) = a.val + k := by
  have h : a + (k : ZMod R) = (((a.val : ℤ) + k : ℤ) : ZMod R) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

/-- Away from the cut, the representative moves by the offset. -/
private theorem val_offs_of_margin {R S t : ℕ} [NeZero R] (a u : ZMod R) (v : ℤ)
    (ha : S + 1 ≤ a.val) (ha' : a.val + S + 2 ≤ R) (hu : (u - a).valMinAbs.natAbs ≤ t)
    (hv : t + v.natAbs ≤ S) : (((u + (v : ZMod R)).val : ℕ) : ℤ) = u.val + v := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (u - a).valMinAbs := ⟨_, rfl⟩
  have hu' : u = a + (d : ZMod R) := by
    rw [hd, ZMod.coe_valMinAbs]
    ring
  rw [← hd] at hu
  have h1 := val_add_int a d (by omega) (by omega)
  have h2 := val_add_int a (d + v) (by omega) (by omega)
  rw [hu', add_assoc, ← Int.cast_add, h2, h1]
  ring

section Match

variable {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)} {A' : Finset (Site R' R')}
  {S : ℕ} (m : Match A A' S)

include m in
theorem match_le : R ≤ R' := by
  cases h : m.sameGrid with
  | true => exact (m.same_side h).le
  | false => exact (m.cross h).1

/-- The coordinate formula of a match, read in the target torus. -/
theorem match_coord (x : neighbourhood A S) :
    (m.equiv x).val.1 = ((m.sign 0 * (x.val.1.val : ℤ) + m.shift 0 : ℤ) : ZMod R') ∧
      (m.equiv x).val.2 = ((m.sign 1 * (x.val.2.val : ℤ) + m.shift 1 : ℤ) : ZMod R') := by
  have h (j : Fin 2) :
      (((![((m.equiv x).val.1.val : ℤ), ((m.equiv x).val.2.val : ℤ)] j : ℤ)) : ZMod R') =
        ((m.sign j * (![(x.val.1.val : ℤ), (x.val.2.val : ℤ)] j) + m.shift j : ℤ) : ZMod R') := by
    have hc := m.coordinate x j
    split at hc
    · rw [hc]
    · exact hc
  have h0 := h 0
  have h1 := h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast,
    ZMod.natCast_zmod_val] at h0 h1
  exact ⟨h0, h1⟩

/-- A match moves an offset by its signs. -/
theorem match_apply_add {t : ℕ} (u w : neighbourhood A S) (hu : u.val ∈ neighbourhood A t)
    (v : ℤ × ℤ) (hv : t + v.1.natAbs + v.2.natAbs ≤ S) (hw : w.val = u.val + offs R v) :
    (m.equiv w).val = (m.equiv u).val + offs R' (turn m.sign v) := by
  have hw1 : w.val.1 = u.val.1 + (v.1 : ZMod R) := by rw [hw]; rfl
  have hw2 : w.val.2 = u.val.2 + (v.2 : ZMod R) := by rw [hw]; rfl
  have hdiff : (((w.val.1.val : ℤ) - u.val.1.val : ℤ) : ZMod R') = (v.1 : ZMod R') ∧
      (((w.val.2.val : ℤ) - u.val.2.val : ℤ) : ZMod R') = (v.2 : ZMod R') := by
    cases hs : m.sameGrid with
    | true =>
      obtain rfl := m.same_side hs
      simp [hw1, hw2]
    | false =>
      obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hu
      unfold siteDist at hd
      have hm := m.margin a ha
      have h0 := hm 0 (Or.inl hs)
      have h1 := hm 1 (Or.inl hs)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have e1 := val_offs_of_margin (S := S) a.1 u.val.1 v.1 h0.1 h0.2
        (t := t) (by omega) (by omega)
      have e2 := val_offs_of_margin (S := S) a.2 u.val.2 v.2 h1.1 h1.2
        (t := t) (by omega) (by omega)
      rw [hw1, hw2, e1, e2]
      simp
  obtain ⟨a1, a2⟩ := match_coord m w
  obtain ⟨b1, b2⟩ := match_coord m u
  obtain ⟨d1, d2⟩ := hdiff
  push_cast at a1 a2 b1 b2 d1 d2
  apply Prod.ext
  · change _ = (m.equiv u).val.1 + ((m.sign 0 * v.1 : ℤ) : ZMod R')
    rw [a1, b1]
    push_cast
    linear_combination (m.sign 0 : ZMod R') * d1
  · change _ = (m.equiv u).val.2 + ((m.sign 1 * v.2 : ℤ) : ZMod R')
    rw [a2, b2]
    push_cast
    linear_combination (m.sign 1 : ZMod R') * d2

/-- Squares about a centre at distance `t` from the changed set correspond, `t + 2r ≤ S`. -/
theorem match_mem_ball_iff {t r : ℕ} (y x : neighbourhood A S) (hy : y.val ∈ neighbourhood A t)
    (h : t + 2 * r ≤ S) :
    x.val ∈ ball y.val r ↔ (m.equiv x).val ∈ ball (m.equiv y).val r := by
  constructor
  · intro hx
    obtain ⟨v, h1, h2, he⟩ := (mem_ball_iff_offs _ _ _).mp hx
    refine (mem_ball_iff_offs _ _ _).mpr ⟨turn m.sign v, ?_, ?_, ?_⟩
    · rwa [natAbs_turn_fst m.sign_ok]
    · rwa [natAbs_turn_snd m.sign_ok]
    · exact match_apply_add m y x hy v (by omega) he
  · intro hx
    obtain ⟨v, h1, h2, he⟩ := (mem_ball_iff_offs _ _ _).mp hx
    have h1' : (turn m.sign v).1.natAbs ≤ r := by rwa [natAbs_turn_fst m.sign_ok]
    have h2' : (turn m.sign v).2.natAbs ≤ r := by rwa [natAbs_turn_snd m.sign_ok]
    let u : neighbourhood A S :=
      ⟨y.val + offs R (turn m.sign v), mem_nbhd_add_offs hy _ (by omega)⟩
    have hu := match_apply_add m y u hy (turn m.sign v) (by omega) rfl
    rw [turn_turn m.sign_ok, ← he] at hu
    have : u = x := m.equiv.injective (Subtype.ext hu)
    refine (mem_ball_iff_offs _ _ _).mpr ⟨turn m.sign v, h1', h2', ?_⟩
    rw [← this]

/-- The bijection of the squares about matched centres. -/
@[expose] noncomputable def matchBall {t r : ℕ} (y : neighbourhood A S)
    (hy : y.val ∈ neighbourhood A t) (h : t + 2 * r ≤ S) :
    ball y.val r ≃ ball (m.equiv y).val r where
  toFun x := ⟨(m.equiv ⟨x.val, mem_nbhd_of_mem_ball hy x.2 h⟩).val,
    (match_mem_ball_iff m y _ hy h).mp x.2⟩
  invFun x := ⟨(m.equiv.symm ⟨x.val, mem_nbhd_of_mem_ball
      (match_nbhd m (by omega) y hy) x.2 h⟩).val,
    (match_mem_ball_iff m y _ hy h).mpr (by simp)⟩
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem matchBall_val {t r : ℕ} (y : neighbourhood A S) (hy : y.val ∈ neighbourhood A t)
    (h : t + 2 * r ≤ S) (x : ball y.val r) :
    (matchBall m y hy h x).val = (m.equiv ⟨x.val, mem_nbhd_of_mem_ball hy x.2 h⟩).val := (rfl)

/-- Distances from a centre at distance `t` from the changed set are preserved up to `S - t`. -/
theorem match_siteDist {t : ℕ} (y x : neighbourhood A S) (hy : y.val ∈ neighbourhood A t)
    (h : t + siteDist x.val y.val ≤ S) :
    siteDist (m.equiv x).val (m.equiv y).val = siteDist x.val y.val := by
  obtain ⟨v, hv, h1, h2, he⟩ := exists_offs x.val y.val
  have hR := match_le m
  rw [match_apply_add m y x hy v (by omega) he, siteDist_add_offs, ← hv,
    natAbs_turn_fst m.sign_ok, natAbs_turn_snd m.sign_ok]
  · rw [natAbs_turn_fst m.sign_ok]; omega
  · rw [natAbs_turn_snd m.sign_ok]; omega

/-- A match moves a unit step by its sign. -/
theorem match_step {t : ℕ} (u w : neighbourhood A S) (hu : u.val ∈ neighbourhood A t)
    (ht : t + 1 ≤ S) (i : Fin 2) (hw : w.val = u.val + step R R i) :
    (m.equiv w).val = (m.equiv u).val + offs R' (turn m.sign (unit i)) := by
  refine match_apply_add m u w hu (unit i) ?_ (by rwa [offs_unit])
  fin_cases i <;> simp [unit] <;> omega

end Match

/-- A unit step turned by a sign is a bond, possibly read from its other end. -/
theorem bond_of_turn {R : ℕ} {σ : Fin 2 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (a b : Site R R)
    (i : Fin 2) (h : b = a + offs R (turn σ (unit i))) :
    ∃ e : Bond R, (e.1 = a ∧ e.tip = b) ∨ (e.1 = b ∧ e.tip = a) := by
  rcases hσ i with hs | hs
  · have ht : turn σ (unit i) = unit i := by fin_cases i <;> simp_all [turn, unit]
    rw [ht, offs_unit] at h
    exact ⟨(a, i), Or.inl ⟨rfl, h.symm⟩⟩
  · have ht : turn σ (unit i) = -unit i := by fin_cases i <;> simp_all [turn, unit]
    rw [ht, offs_neg, offs_unit, ← sub_eq_add_neg] at h
    refine ⟨(b, i), Or.inr ⟨rfl, ?_⟩⟩
    change b + step R R i = a
    rw [h, sub_add_cancel]

/-- Bonds with both ends near the changed set correspond. -/
theorem match_bond {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {S t : ℕ} (m : Match A A' S) (e : Bond R)
    (h1 : e.1 ∈ neighbourhood A S) (h2 : e.tip ∈ neighbourhood A S)
    (hc : e.1 ∈ neighbourhood A t) (ht : t + 1 ≤ S) :
    ∃ e' : Bond R',
      (e'.1 = (m.equiv ⟨e.1, h1⟩).val ∧ e'.tip = (m.equiv ⟨e.tip, h2⟩).val) ∨
      (e'.1 = (m.equiv ⟨e.tip, h2⟩).val ∧ e'.tip = (m.equiv ⟨e.1, h1⟩).val) :=
  bond_of_turn m.sign_ok _ _ e.2 (match_step m ⟨e.1, h1⟩ ⟨e.tip, h2⟩ hc ht e.2 rfl)

/-! ## The two coordinates of a cut grid -/

/-- The fine coordinate `a` has offset `o` in the interval `Y`. -/
@[expose] def Cell (g : Grid) (a : ZMod g.fine) (Y : ZMod g.coarse) (o : ℕ) : Prop :=
  o < g.width Y.val ∧ a.val = axisStart g.L g.remainder Y.val + o

theorem axisStart_succ (g : Grid) (y : ℕ) :
    axisStart g.L g.remainder (y + 1) = axisStart g.L g.remainder y + g.width y := by
  unfold axisStart Grid.width
  rw [Nat.mul_succ]
  split <;> omega

theorem axisStart_coarse {g : Grid} (hg : g.Legal) :
    axisStart g.L g.remainder g.coarse = g.fine := by
  unfold axisStart
  rw [min_eq_right hg.2.2.2.2]
  unfold Grid.remainder
  have := hg.2.2.1
  omega

theorem axisStart_mono (L r : ℕ) : Monotone (axisStart L r) := fun a b h => by
  unfold axisStart
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (min_le_min_right _ h)

/-- The cells of the two coordinates of a site. -/
theorem cell_index {g : Grid} (hg : g.Legal) (x : g.X) :
    Cell g x.1 (g.index x).1 (x.1.val - axisStart g.L g.remainder (g.index x).1.val) ∧
      Cell g x.2 (g.index x).2 (x.2.val - axisStart g.L g.remainder (g.index x).2.val) := by
  have h0 := CompactMinimumComparison.partition_index g hg x 0
  have h1 := CompactMinimumComparison.partition_index g hg x 1
  simp only [ite_true, one_ne_zero, ite_false, axisStart_succ] at h0 h1
  unfold Cell
  omega

theorem cell_unique {g : Grid} (hg : g.Legal) {a : ZMod g.fine} {Y Z : ZMod g.coarse} {o p : ℕ}
    (h : Cell g a Y o) (h' : Cell g a Z p) : Y = Z ∧ o = p := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have key {Y : ZMod g.coarse} {o : ℕ} (h : Cell g a Y o) :
      axisIndex g.L g.remainder a.val = Y.val :=
    CompactMinimumComparison.axis_eq hL (by have := h.2; omega)
      (by rw [axisStart_succ]; have := h.1; have := h.2; omega)
  have hY : Y = Z := ZMod.val_injective _ ((key h).symm.trans (key h'))
  subst hY
  have := h.2
  have := h'.2
  exact ⟨rfl, by omega⟩

theorem cell_inj {g : Grid} {a b : ZMod g.fine} {Y : ZMod g.coarse} {o : ℕ}
    (h : Cell g a Y o) (h' : Cell g b Y o) : a = b :=
  ZMod.val_injective _ (h.2.trans h'.2.symm)

/-- The next fine coordinate. -/
theorem cell_succ {g : Grid} (hg : g.Legal) {a : ZMod g.fine} {Y : ZMod g.coarse} {o : ℕ}
    (h : Cell g a Y o) :
    (o + 1 < g.width Y.val → Cell g (a + 1) Y (o + 1)) ∧
      (o + 1 = g.width Y.val → Cell g (a + 1) (Y + 1) 0) := by
  have hfine : 1 < g.fine := by
    have := hg.2.2.1
    have := hg.1
    have := hg.2.1
    nlinarith
  have hcoarse : 1 < g.coarse := by have := hg.1; omega
  have : Fact (1 < g.fine) := ⟨hfine⟩
  have : Fact (1 < g.coarse) := ⟨hcoarse⟩
  have hY := ZMod.val_lt Y
  have hend : axisStart g.L g.remainder (Y.val + 1) ≤ g.fine :=
    (axisStart_mono _ _ (by omega : Y.val + 1 ≤ g.coarse)).trans_eq (axisStart_coarse hg)
  rw [axisStart_succ] at hend
  obtain ⟨ho, ha⟩ := h
  have hval : (a + 1).val = (a.val + 1) % g.fine := by rw [ZMod.val_add, ZMod.val_one]
  constructor
  · intro h
    exact ⟨h, by rw [hval, Nat.mod_eq_of_lt (by omega)]; omega⟩
  · intro h
    refine ⟨by unfold Grid.width; have := hg.2.1; omega, ?_⟩
    have hnext : a.val + 1 = axisStart g.L g.remainder (Y.val + 1) := by
      rw [axisStart_succ]; omega
    rw [hval, ZMod.val_add, ZMod.val_one, add_zero]
    by_cases hw : Y.val + 1 < g.coarse
    · rw [Nat.mod_eq_of_lt hw]
      have h1 : axisStart g.L g.remainder (Y.val + 1 + 1) ≤ g.fine :=
        (axisStart_mono _ _ (by omega : Y.val + 1 + 1 ≤ g.coarse)).trans_eq (axisStart_coarse hg)
      rw [axisStart_succ g (Y.val + 1)] at h1
      have hwpos : 0 < g.width (Y.val + 1) := by unfold Grid.width; have := hg.2.1; omega
      rw [Nat.mod_eq_of_lt (by omega), hnext]
    · have he : Y.val + 1 = g.coarse := by omega
      rw [he, Nat.mod_self, hnext, he, axisStart_coarse hg, Nat.mod_self]
      simp [axisStart]

/-! ## Fine squares under grid offsets -/

/-- The offset after a sign, in an interval of width `w`. -/
@[expose] def flip (s : ℤ) (w o : ℕ) : ℕ := if s = 1 then o else w - 1 - o

/-- One axis of the step lemma: consecutive coordinates go to consecutive coordinates, in the
direction of the sign. -/
private theorem axis_step {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {a : ZMod g.fine} {b d : ZMod g'.fine} {B C : ZMod g.coarse}
    {B' C' : ZMod g'.coarse} {o p : ℕ} (ha : Cell g a B o) (hc : Cell g (a + 1) C p)
    (hb : Cell g' b B' (flip s (g.width B.val) o))
    (hd : Cell g' d C' (flip s (g.width C.val) p))
    (hB : g.width B.val = g'.width B'.val) (hC : g.width C.val = g'.width C'.val)
    (hsame : C = B → C' = B') (hnext : C = B + 1 → C' = B' + (s : ZMod g'.coarse)) :
    d = b + (s : ZMod g'.fine) := by
  have ho := ha.1
  by_cases h : o + 1 < g.width B.val
  · obtain ⟨rfl, rfl⟩ := cell_unique hg hc ((cell_succ hg ha).1 h)
    obtain rfl := hsame rfl
    rcases hs with rfl | rfl
    · simp only [flip, ite_true] at hb hd
      rw [Int.cast_one]
      exact cell_inj hd ((cell_succ hg' hb).1 (by omega))
    · simp only [flip, show (-1 : ℤ) ≠ 1 by decide, ite_false] at hb hd
      have h1 := (cell_succ hg' hd).1 (by omega)
      rw [show g.width C.val - 1 - (o + 1) + 1 = g.width C.val - 1 - o by omega] at h1
      rw [Int.cast_neg, Int.cast_one, ← cell_inj h1 hb]
      ring
  · have he : o + 1 = g.width B.val := by omega
    obtain ⟨rfl, rfl⟩ := cell_unique hg hc ((cell_succ hg ha).2 he)
    obtain rfl := hnext rfl
    rcases hs with rfl | rfl
    · simp only [flip, ite_true] at hb hd
      rw [Int.cast_one] at hd ⊢
      exact cell_inj hd ((cell_succ hg' hb).2 (by omega))
    · simp only [flip, show (-1 : ℤ) ≠ 1 by decide, ite_false, Nat.sub_zero] at hb hd
      have hw : 0 < g.width (B + 1).val := by unfold Grid.width; have := hg.2.1; omega
      have h1 := (cell_succ hg' hd).2 (by omega)
      rw [show B' + ((-1 : ℤ) : ZMod g'.coarse) + 1 = B' by push_cast; ring] at h1
      rw [show g.width B.val - 1 - o = 0 by omega] at hb
      rw [Int.cast_neg, Int.cast_one, ← cell_inj h1 hb]
      ring

section Fine

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {S : ℕ} {m : Match A A' S}
  (P : RulePatchMap g.index id g'.index id m)

theorem fine_index (x : {x : g.X // g.index x ∈ neighbourhood A S}) :
    g'.index (P.fine x).val = (m.equiv ⟨g.index x.val, x.2⟩).val :=
  P.fine_block x

theorem observation_val (y : {y : g.Y // id y ∈ neighbourhood A S}) :
    (P.observation y).val = (m.equiv ⟨y.val, y.2⟩).val :=
  P.obs_block y

variable {P}

/-- The grid offsets, read as cells of the image. -/
theorem fine_cell (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    (x : {x : g.X // g.index x ∈ neighbourhood A S}) :
    let o1 := x.val.1.val - axisStart g.L g.remainder (g.index x.val).1.val
    let o2 := x.val.2.val - axisStart g.L g.remainder (g.index x.val).2.val
    g.width (g.index x.val).1.val = g'.width (g'.index (P.fine x).val).1.val ∧
    g.width (g.index x.val).2.val = g'.width (g'.index (P.fine x).val).2.val ∧
    Cell g' (P.fine x).val.1 (g'.index (P.fine x).val).1
      (flip (m.sign 0) (g.width (g.index x.val).1.val) o1) ∧
    Cell g' (P.fine x).val.2 (g'.index (P.fine x).val).2
      (flip (m.sign 1) (g.width (g.index x.val).2.val) o2) := by
  intro o1 o2
  have h0 := hP x 0
  have h1 := hP x 1
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  obtain ⟨c1, c2⟩ := cell_index hg x.val
  obtain ⟨d1, d2⟩ := cell_index hg' (P.fine x).val
  have key (s : ℤ) (w w' o o' : ℕ) (hw : w = w') (ho : o < w) (ho' : o' < w')
      (h : if s = 1 then o = o' else o + o' + 1 = w) : o' = flip s w o := by
    unfold flip
    split at h <;> rename_i hs
    · rw [ite_eq_left hs]; exact h.symm
    · rw [ite_eq_right hs]; omega
  refine ⟨h0.1, h1.1, ?_, ?_⟩
  · rw [← key (m.sign 0) _ _ _ _ h0.1 c1.1 d1.1 h0.2]
    exact d1
  · rw [← key (m.sign 1) _ _ _ _ h1.1 c2.1 d2.1 h1.2]
    exact d2

/-- A unit step of the fine torus is moved by the sign of its axis, also across a cut. -/
theorem fine_step (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    (x x' : {x : g.X // g.index x ∈ neighbourhood A S}) (i : Fin 2)
    (hx : x'.val = x.val + step g.fine g.fine i) {t : ℕ}
    (hc : g.index x.val ∈ neighbourhood A t ∨ g.index x'.val ∈ neighbourhood A t)
    (ht : t + 1 ≤ S) :
    (P.fine x').val = (P.fine x).val + offs g'.fine (turn m.sign (unit i)) := by
  have : Fact (1 < g.coarse) := ⟨by have := hg.1; omega⟩
  have : Fact (1 < g'.coarse) := ⟨by have := hg'.1; omega⟩
  obtain ⟨c1, c2⟩ := cell_index hg x.val
  obtain ⟨c1', c2'⟩ := cell_index hg x'.val
  obtain ⟨w1, w2, d1, d2⟩ := fine_cell hg hg' hP x
  obtain ⟨w1', w2', d1', d2'⟩ := fine_cell hg hg' hP x'
  -- the move of the block
  have hcoarse (v : ℤ × ℤ) (hv : v = 0 ∨ v = unit i)
      (he : g.index x'.val = g.index x.val + offs g.coarse v) :
      g'.index (P.fine x').val =
        g'.index (P.fine x).val + offs g'.coarse (turn m.sign v) := by
    have hlen : v.1.natAbs + v.2.natAbs ≤ 1 := by
      rcases hv with rfl | rfl
      · simp
      · fin_cases i <;> simp [unit]
    rw [fine_index, fine_index]
    rcases hc with hc | hc
    · exact match_apply_add m ⟨_, x.2⟩ ⟨_, x'.2⟩ hc v (by omega) he
    · have h := match_apply_add m ⟨_, x'.2⟩ ⟨_, x.2⟩ hc (-v)
        (by simp only [Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg]; omega)
        (show g.index x.val = g.index x'.val + offs g.coarse (-v) by
          rw [offs_neg, he, add_neg_cancel_right])
      rw [turn_neg, offs_neg] at h
      rw [h, neg_add_cancel_right]
  have hxx : x'.val.1 = x.val.1 + (step g.fine g.fine i).1 ∧
      x'.val.2 = x.val.2 + (step g.fine g.fine i).2 := by
    rw [hx]; exact ⟨rfl, rfl⟩
  -- the offsets of the new site
  generalize x'.val.1.val - axisStart g.L g.remainder (g.index x'.val).1.val = p1 at c1' d1'
  generalize x'.val.2.val - axisStart g.L g.remainder (g.index x'.val).2.val = p2 at c2' d2'
  fin_cases i
  · simp only [step, Fin.zero_eta, Matrix.cons_val_zero, add_zero] at hxx
    obtain ⟨e1, e2⟩ := hxx
    rw [e1] at c1'
    rw [e2] at c2'
    obtain ⟨hB2, ho2⟩ := cell_unique hg c2' c2
    have hB1 : (g.index x'.val).1 = (g.index x.val).1 ∨
        (g.index x'.val).1 = (g.index x.val).1 + 1 := by
      by_cases h : x.val.1.val - axisStart g.L g.remainder (g.index x.val).1.val + 1 <
          g.width (g.index x.val).1.val
      · exact Or.inl (cell_unique hg c1' ((cell_succ hg c1).1 h)).1
      · have h1 := c1.1
        exact Or.inr (cell_unique hg c1' ((cell_succ hg c1).2 (by omega))).1
    have hblk : ∀ v : ℤ × ℤ, v = 0 ∨ v = unit 0 →
        (g.index x'.val).1 = (g.index x.val).1 + (v.1 : ZMod g.coarse) → v.2 = 0 →
        (g'.index (P.fine x').val).1 =
            (g'.index (P.fine x).val).1 + ((m.sign 0 * v.1 : ℤ) : ZMod g'.coarse) ∧
          (g'.index (P.fine x').val).2 = (g'.index (P.fine x).val).2 := by
      intro v hv h1 h2
      have h := hcoarse v hv (Prod.ext h1 (by simp [offs, h2, hB2]))
      rw [h]
      exact ⟨rfl, by simp [offs, turn, h2]⟩
    have h2' : (g'.index (P.fine x').val).2 = (g'.index (P.fine x).val).2 := by
      rcases hB1 with h | h
      · exact (hblk 0 (Or.inl rfl) (by simp [h]) rfl).2
      · exact (hblk (unit 0) (Or.inr rfl) (by simp [unit, h]) rfl).2
    refine Prod.ext ?_ ?_
    · have h := axis_step hg hg' (m.sign_ok 0) c1 c1' d1 d1' w1 w1'
        (fun h => by
          have := (hblk 0 (Or.inl rfl) (by simp [h]) rfl).1
          simpa using this)
        (fun h => by
          have := (hblk (unit 0) (Or.inr rfl) (by simp [unit, h]) rfl).1
          simpa [unit] using this)
      simpa [offs, turn, unit] using h
    · rw [h2', hB2, ho2] at d2'
      have h := cell_inj d2' d2
      simpa [offs, turn, unit] using h
  · simp only [step, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero] at hxx
    obtain ⟨e1, e2⟩ := hxx
    rw [e1] at c1'
    rw [e2] at c2'
    obtain ⟨hB1, ho1⟩ := cell_unique hg c1' c1
    have hB2 : (g.index x'.val).2 = (g.index x.val).2 ∨
        (g.index x'.val).2 = (g.index x.val).2 + 1 := by
      by_cases h : x.val.2.val - axisStart g.L g.remainder (g.index x.val).2.val + 1 <
          g.width (g.index x.val).2.val
      · exact Or.inl (cell_unique hg c2' ((cell_succ hg c2).1 h)).1
      · have h2 := c2.1
        exact Or.inr (cell_unique hg c2' ((cell_succ hg c2).2 (by omega))).1
    have hblk : ∀ v : ℤ × ℤ, v = 0 ∨ v = unit 1 →
        (g.index x'.val).2 = (g.index x.val).2 + (v.2 : ZMod g.coarse) → v.1 = 0 →
        (g'.index (P.fine x').val).2 =
            (g'.index (P.fine x).val).2 + ((m.sign 1 * v.2 : ℤ) : ZMod g'.coarse) ∧
          (g'.index (P.fine x').val).1 = (g'.index (P.fine x).val).1 := by
      intro v hv h2 h1
      have h := hcoarse v hv (Prod.ext (by simp [offs, h1, hB1]) h2)
      rw [h]
      exact ⟨rfl, by simp [offs, turn, h1]⟩
    have h1' : (g'.index (P.fine x').val).1 = (g'.index (P.fine x).val).1 := by
      rcases hB2 with h | h
      · exact (hblk 0 (Or.inl rfl) (by simp [h]) rfl).2
      · exact (hblk (unit 1) (Or.inr rfl) (by simp [unit, h]) rfl).2
    refine Prod.ext ?_ ?_
    · rw [h1', hB1, ho1] at d1'
      have h := cell_inj d1' d1
      simpa [offs, turn, unit] using h
    · have h := axis_step hg hg' (m.sign_ok 1) c2 c2' d2 d2' w2 w2'
        (fun h => by
          have := (hblk 0 (Or.inl rfl) (by simp [h]) rfl).1
          simpa using this)
        (fun h => by
          have := (hblk (unit 1) (Or.inr rfl) (by simp [unit, h]) rfl).1
          simpa [unit] using this)
      simpa [offs, turn, unit] using h

/-- The blocks of an offset square stay near the changed set. -/
theorem index_add_offs_mem (hg : g.Legal) {t s : ℕ} {x : g.X} (hx : g.index x ∈ neighbourhood A t)
    (v : ℤ × ℤ) (h : t + v.1.natAbs + v.2.natAbs ≤ s) :
    g.index (x + offs g.fine v) ∈ neighbourhood A s := by
  have h1 := (CompactMinimumComparison.index_dist_le g hg (x + offs g.fine v) x).trans
    (siteDist_add_offs_le x v)
  exact nbhd_mono (by omega) (nbhd_of_dist hx h1)

theorem index_mem_of_mem_ball (hg : g.Legal) {t r s : ℕ} {x y : g.X}
    (hy : g.index y ∈ neighbourhood A t) (hx : x ∈ ball y r) (h : t + 2 * r ≤ s) :
    g.index x ∈ neighbourhood A s := by
  obtain ⟨v, h1, h2, rfl⟩ := (mem_ball_iff_offs _ _ _).mp hx
  exact index_add_offs_mem hg hy v (by omega)

/-- The fine lift moves an offset by the signs of the match. -/
theorem fine_apply_add (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {t : ℕ}
    (x x' : {x : g.X // g.index x ∈ neighbourhood A S}) (hc : g.index x.val ∈ neighbourhood A t)
    (v : ℤ × ℤ) (hv : t + v.1.natAbs + v.2.natAbs ≤ S) (hx : x'.val = x.val + offs g.fine v) :
    (P.fine x').val = (P.fine x).val + offs g'.fine (turn m.sign v) := by
  induction h : v.1.natAbs + v.2.natAbs generalizing v x' with
  | zero =>
    have h0 : v = 0 := by
      apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    subst h0
    rw [offs_zero, add_zero] at hx
    rw [turn_zero, offs_zero, add_zero, Subtype.ext hx]
  | succ n ih =>
    obtain ⟨w, i, hw, hcase⟩ : ∃ (w : ℤ × ℤ) (i : Fin 2), w.1.natAbs + w.2.natAbs = n ∧
        (v = w + unit i ∨ w = v + unit i) := by
      by_cases h1 : 0 < v.1
      · exact ⟨(v.1 - 1, v.2), 0, by dsimp only; omega, Or.inl (by simp [unit])⟩
      by_cases h2 : v.1 < 0
      · exact ⟨(v.1 + 1, v.2), 0, by dsimp only; omega, Or.inr (by simp [unit, Prod.ext_iff])⟩
      by_cases h3 : 0 < v.2
      · exact ⟨(v.1, v.2 - 1), 1, by dsimp only; omega, Or.inl (by simp [unit])⟩
      · exact ⟨(v.1, v.2 + 1), 1, by dsimp only; omega, Or.inr (by simp [unit, Prod.ext_iff])⟩
    let z : {x : g.X // g.index x ∈ neighbourhood A S} :=
      ⟨x.val + offs g.fine w, index_add_offs_mem hg hc w (by omega)⟩
    have hz : g.index z.val ∈ neighbourhood A (t + n) := index_add_offs_mem hg hc w (by omega)
    have hPz := ih z w (by omega) rfl hw
    rcases hcase with rfl | hcase
    · have hs := fine_step hg hg' hP z x' i
        (by rw [hx, offs_add, offs_unit, ← add_assoc]) (Or.inl hz) (by omega)
      rw [hs, hPz, turn_add, offs_add, add_assoc]
    · have hs := fine_step hg hg' hP x' z i
        (by
          change x.val + offs g.fine w = x'.val + step g.fine g.fine i
          rw [hx, hcase, offs_add, offs_unit, ← add_assoc])
        (Or.inr hz) (by omega)
      rw [hPz, hcase, turn_add, offs_add, ← add_assoc] at hs
      exact (add_right_cancel hs).symm

/-- Fine squares about a site whose block is at distance `t` from the changed set correspond. -/
theorem fine_mem_ball_iff (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {t r : ℕ}
    (y x : {x : g.X // g.index x ∈ neighbourhood A S}) (hy : g.index y.val ∈ neighbourhood A t)
    (h : t + 2 * r ≤ S) :
    x.val ∈ ball y.val r ↔ (P.fine x).val ∈ ball (P.fine y).val r := by
  constructor
  · intro hx
    obtain ⟨v, h1, h2, he⟩ := (mem_ball_iff_offs _ _ _).mp hx
    refine (mem_ball_iff_offs _ _ _).mpr ⟨turn m.sign v, ?_, ?_, ?_⟩
    · rwa [natAbs_turn_fst m.sign_ok]
    · rwa [natAbs_turn_snd m.sign_ok]
    · exact fine_apply_add hg hg' hP y x hy v (by omega) he
  · intro hx
    obtain ⟨v, h1, h2, he⟩ := (mem_ball_iff_offs _ _ _).mp hx
    have h1' : (turn m.sign v).1.natAbs ≤ r := by rwa [natAbs_turn_fst m.sign_ok]
    have h2' : (turn m.sign v).2.natAbs ≤ r := by rwa [natAbs_turn_snd m.sign_ok]
    let u : {x : g.X // g.index x ∈ neighbourhood A S} :=
      ⟨y.val + offs g.fine (turn m.sign v), index_add_offs_mem hg hy _ (by omega)⟩
    have hu := fine_apply_add hg hg' hP y u hy (turn m.sign v) (by omega) rfl
    rw [turn_turn m.sign_ok, ← he] at hu
    have : u = x := P.fine.injective (Subtype.ext hu)
    refine (mem_ball_iff_offs _ _ _).mpr ⟨turn m.sign v, h1', h2', ?_⟩
    rw [← this]

/-- The bijection of the fine squares about matched centres. -/
@[expose] noncomputable def fineBall (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    {t r : ℕ} (y : {x : g.X // g.index x ∈ neighbourhood A S})
    (hy : g.index y.val ∈ neighbourhood A t) (h : t + 2 * r ≤ S) :
    ball y.val r ≃ ball (P.fine y).val r where
  toFun x := ⟨(P.fine ⟨x.val, index_mem_of_mem_ball hg hy x.2 h⟩).val,
    (fine_mem_ball_iff hg hg' hP y _ hy h).mp x.2⟩
  invFun x := ⟨(P.fine.symm ⟨x.val, index_mem_of_mem_ball hg'
      (by rw [fine_index]; exact match_nbhd m (by omega) _ hy) x.2 h⟩).val,
    (fine_mem_ball_iff hg hg' hP y _ hy h).mpr (by simp)⟩
  left_inv x := by simp
  right_inv x := by simp

theorem fineBall_val (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {t r : ℕ}
    (y : {x : g.X // g.index x ∈ neighbourhood A S}) (hy : g.index y.val ∈ neighbourhood A t)
    (h : t + 2 * r ≤ S) (x : ball y.val r) :
    (fineBall hg hg' hP y hy h x).val =
      (P.fine ⟨x.val, index_mem_of_mem_ball hg hy x.2 h⟩).val := (rfl)

/-- Fine distances from a centre are preserved, if the target torus is not smaller. -/
theorem fine_siteDist (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {t : ℕ}
    (hR : g.fine ≤ g'.fine) (y x : {x : g.X // g.index x ∈ neighbourhood A S})
    (hy : g.index y.val ∈ neighbourhood A t) (h : t + siteDist x.val y.val ≤ S) :
    siteDist (P.fine x).val (P.fine y).val = siteDist x.val y.val := by
  obtain ⟨v, hv, h1, h2, he⟩ := exists_offs x.val y.val
  rw [fine_apply_add hg hg' hP y x hy v (by omega) he, siteDist_add_offs, ← hv,
    natAbs_turn_fst m.sign_ok, natAbs_turn_snd m.sign_ok]
  · rw [natAbs_turn_fst m.sign_ok]; omega
  · rw [natAbs_turn_snd m.sign_ok]; omega

/-- Fine bonds with both ends over the neighbourhood correspond. -/
theorem fine_bond (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {t : ℕ}
    (e : Bond g.fine) (h1 : g.index e.1 ∈ neighbourhood A S)
    (h2 : g.index e.tip ∈ neighbourhood A S) (hc : g.index e.1 ∈ neighbourhood A t)
    (ht : t + 1 ≤ S) :
    ∃ e' : Bond g'.fine,
      (e'.1 = (P.fine ⟨e.1, h1⟩).val ∧ e'.tip = (P.fine ⟨e.tip, h2⟩).val) ∨
      (e'.1 = (P.fine ⟨e.tip, h2⟩).val ∧ e'.tip = (P.fine ⟨e.1, h1⟩).val) :=
  bond_of_turn m.sign_ok _ _ e.2
    (fine_step hg hg' hP ⟨e.1, h1⟩ ⟨e.tip, h2⟩ e.2 rfl (Or.inl hc) ht)

end Fine

end SigmaModel.FineMatch

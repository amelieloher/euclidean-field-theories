module

public import SigmaModel.Proofs.Stiff.BlockFineMatch.Geometry
public import SigmaModel.Proofs.Stiff.GluedFineMatch.Lift
public import SigmaModel.Statements.Stiff.MatchedEnergyParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lifting offsets for `BlockFineMatch` (P2:L973–978, L2440–2450)

The reserve of one block lets the fine step lemma act up to the observation margin. The
displacement is constant over each connected component of changed blocks.
-/

public section

namespace SigmaModel.BlockFineMatch

open Compact FineMatch GluedFineMatch GluedGraphGrowth
open CompactMinimumComparison (blockOrigin)

abbrev Dom (g : Grid) (A : Finset g.Y) (s : ℕ) :=
  {x : g.X // g.index x ∈ neighbourhood A s}

abbrev AxisMoved {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    (m : Match A A' s) (j : Fin 2) : Prop :=
  m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0

structure LiftData {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m) : Prop where
  legal : g.Legal
  legal' : g'.Legal
  scale : g.L = g'.L
  margin : 4 ≤ s
  sameSide : m.sameGrid = true → g.fine = g'.fine
  offsets : P.GridOffsets

/-- The integer displacement of the fine lift on one axis. -/
@[expose] def displacement {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m) (j : Fin 2)
    (y : Dom g A s) : ℤ :=
  ((crd (P.fine y).val j).val : ℤ) - m.sign j * ((crd y.val j).val : ℤ)

/-- Displacements agree in the target torus, and also in cut coordinates on a single grid. -/
@[expose] def ShiftAgree (same : Bool) (R : ℕ) (a b : ℤ) : Prop :=
  (a : ZMod R) = (b : ZMod R) ∧ (same = true → a = b)

private theorem ShiftAgree.of_eq {same : Bool} {R : ℕ} {a b : ℤ} (h : a = b) :
    ShiftAgree same R a b := h ▸ ⟨rfl, fun _ => rfl⟩

theorem ShiftAgree.trans {same : Bool} {R : ℕ} {a b c : ℤ} (h : ShiftAgree same R a b)
    (h' : ShiftAgree same R b c) : ShiftAgree same R a c :=
  ⟨h.1.trans h'.1, fun e => (h.2 e).trans (h'.2 e)⟩

section Lift

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
  {P : RulePatchMap g.index id g'.index id m} (H : LiftData P)

/-- The desired radius leaves a full fine step before the distance limit for the block patch. -/
theorem radius_lt (hL : 0 < g.L) (hs : 4 ≤ s) : g.L * (s - 2) / 2 < g.L * (s - 2) :=
  Nat.div_lt_self (Nat.mul_pos hL (by omega)) (by decide)

private theorem width_lt (hL : 2 ≤ g.L) (hs : 4 ≤ s) : g.L + 1 < g.L * (s - 2) :=
  (show g.L + 1 < g.L * 2 by omega).trans_le (Nat.mul_le_mul_left _ (by omega))

/-- Short fine offsets from a changed block stay at least one block inside the match. -/
theorem index_mem_of_short (hg : g.Legal) (hs : 2 ≤ s) {x y : g.X} (hy : g.index y ∈ A)
    (hd : siteDist x y < g.L * (s - 2)) : g.index x ∈ neighbourhood A (s - 1) :=
  mem_nbhd.mpr ⟨g.index y, hy, (index_dist_of_lt_mul hg hd).trans (by omega)⟩

include H

/-- Short fine offsets are transported by the signs of the block match. -/
theorem lift_offset (y x : Dom g A s) (hy : g.index y.val ∈ A) (v : ℤ × ℤ)
    (hv : v.1.natAbs + v.2.natAbs < g.L * (s - 2)) (he : x.val = y.val + offs g.fine v) :
    (P.fine x).val = (P.fine y).val + offs g'.fine (turn m.sign v) := by
  have hs := H.margin
  refine fine_apply_path H.legal H.legal' H.offsets (t := s - 1) (by omega)
    y (fun w hw => ?_) v le_rfl x he
  exact index_mem_of_short H.legal (by omega) hy
    ((siteDist_add_offs_le _ _).trans_lt (hw.trans_lt hv))

theorem source_far (y : Dom g A s) (hy : g.index y.val ∈ A) {j : Fin 2} (h : AxisMoved m j) :
    Far (g.L * (s + 1)) (crd y.val j) := by
  simpa [crd] using far_of_margin H.legal (t := 0) (Nat.zero_le s) j
    (fun a ha => m.margin a ha j h) (mem_nbhd.mpr ⟨g.index y.val, hy, by simp [siteDist]⟩)

theorem target_far (y : Dom g A s) (hy : g.index y.val ∈ A) {j : Fin 2}
    (hs : m.sameGrid = true) (h : m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
    Far (g'.L * (s + 1)) (crd (P.fine y).val j) := by
  have hb : g'.index (P.fine y).val ∈ A' := by
    rw [fine_index]
    exact (m.changed ⟨g.index y.val, y.2⟩).1 hy
  simpa [crd] using far_of_margin H.legal' (t := 0) (Nat.zero_le s) j
    (fun a ha => m.target_margin a ha j hs h) (mem_nbhd.mpr ⟨_, hb, by simp [siteDist]⟩)

private theorem unchanged_displacement (y : Dom g A s) {j : Fin 2}
    (h : ¬AxisMoved m j) : displacement P j y = 0 := by
  obtain ⟨hs, hsign, hshift⟩ : m.sameGrid = true ∧ m.sign j = 1 ∧ m.shift j = 0 := by
    simpa only [AxisMoved, not_or, not_not, Bool.not_eq_false] using h
  have hrem : g.remainder = g'.remainder := by
    unfold Grid.remainder
    rw [H.sameSide hs, H.scale, m.same_side hs]
  have hb : (crd (g'.index (P.fine y).val) j).val = (crd (g.index y.val) j).val := by
    rw [fine_index]
    have hc := m.coordinate ⟨g.index y.val, y.2⟩ j
    rw [ite_eq_left hs, hsign, hshift, one_mul, add_zero] at hc
    fin_cases j <;> exact Int.ofNat_inj.mp hc
  have hp := (offsets P H.offsets y j).2
  rw [ite_eq_left hsign, hb, ← H.scale, ← hrem] at hp
  have ha := (interval H.legal y.val j).1
  have ha' := (interval H.legal' (P.fine y).val j).1
  rw [hb, ← H.scale, ← hrem] at ha'
  unfold displacement
  rw [hsign, one_mul]
  omega

private theorem same_block_displacement (y x : Dom g A s) (h : g.index x.val = g.index y.val)
    (j : Fin 2) : displacement P j x = displacement P j y := by
  have h' : g'.index (P.fine x).val = g'.index (P.fine y).val := by
    rw [fine_index, fine_index]
    exact congrArg (fun a => (m.equiv a).val) (Subtype.ext h)
  have ho := (offsets P H.offsets x j).2
  have ho' := (offsets P H.offsets y j).2
  have hx := (interval H.legal x.val j).1
  have hy := (interval H.legal y.val j).1
  have hx' := (interval H.legal' (P.fine x).val j).1
  have hy' := (interval H.legal' (P.fine y).val j).1
  rw [h, h'] at ho
  rw [h] at hx
  rw [h'] at hx'
  rcases m.sign_ok j with hs | hs
  · simp only [hs, ite_true] at ho ho'
    simp only [displacement, hs, one_mul]
    omega
  · simp only [hs, show (-1 : ℤ) ≠ 1 by decide, ite_false] at ho ho'
    simp only [displacement, hs, neg_one_mul]
    omega

omit H in
private theorem crd_add_offs {R : ℕ} (x : Site R R) (v : ℤ × ℤ) (j : Fin 2) :
    crd (x + offs R v) j = crd x j + ((![v.1, v.2] j : ℤ) : ZMod R) := by
  fin_cases j <;> simp [crd, offs]

omit H in
private theorem crd_turn (σ : Fin 2 → ℤ) (v : ℤ × ℤ) (j : Fin 2) :
    ![(turn σ v).1, (turn σ v).2] j = σ j * ![v.1, v.2] j := by
  fin_cases j <;> simp [turn]

omit H in
private theorem abs_crd_le (v : ℤ × ℤ) (j : Fin 2) :
    (![v.1, v.2] j).natAbs ≤ v.1.natAbs + v.2.natAbs := by
  fin_cases j <;> simp

/-- A short offset about a changed site keeps the same displacement of the fine lift. -/
theorem offset_displacement (y x : Dom g A s) (hy : g.index y.val ∈ A) (v : ℤ × ℤ)
    (hv : v.1.natAbs + v.2.natAbs < g.L * (s - 2)) (he : x.val = y.val + offs g.fine v)
    (j : Fin 2) : ShiftAgree m.sameGrid g'.fine (displacement P j x) (displacement P j y) := by
  by_cases hm : AxisMoved m j
  · have hvj : (![v.1, v.2] j).natAbs ≤ g.L * (s + 1) :=
      ((abs_crd_le v j).trans hv.le).trans (Nat.mul_le_mul_left _ (by omega))
    have hval := val_add_far (source_far H y hy hm) hvj
    rw [← crd_add_offs, ← he] at hval
    have himg := congrArg (fun z => crd z j) (lift_offset H y x hy v hv he)
    simp only [crd_add_offs, crd_turn] at himg
    refine ⟨?_, fun hs => ?_⟩
    · unfold displacement
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [himg]
      have hcast := congrArg (fun a : ℤ => (a : ZMod g'.fine)) hval
      simp only [Int.cast_natCast, Int.cast_add] at hcast
      rw [hcast]
      push_cast
      ring
    · have hm' : m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by simpa [AxisMoved, hs] using hm
      have hfar := target_far H y hy hs hm'
      rw [← H.scale] at hfar
      have hvj' : (m.sign j * ![v.1, v.2] j).natAbs ≤ g.L * (s + 1) := by
        rcases m.sign_ok j with h | h <;> simpa [h] using hvj
      have hval' := val_add_far hfar hvj'
      rw [← himg] at hval'
      unfold displacement
      rw [hval, hval']
      ring
  · exact ShiftAgree.of_eq ((unchanged_displacement H x hm).trans
      (unchanged_displacement H y hm).symm)

/-- A connected changed set has one displacement per axis. Along its block chain, the
distance between successive block origins is at most one block width. -/
theorem component_displacement {B : Finset g.Y} (hB : B ⊆ A) (hc : BlockConnected B)
    (y x : Dom g A s) (hy : g.index y.val ∈ B) (hx : g.index x.val ∈ B) (j : Fin 2) :
    ShiftAgree m.sameGrid g'.fine (displacement P j x) (displacement P j y) := by
  let origin (Y : g.Y) (hY : Y ∈ B) : Dom g A s :=
    ⟨blockOrigin g Y, by
      rw [blockOrigin_index H.legal]
      exact mem_nbhd.mpr ⟨Y, hB hY, by simp [siteDist]⟩⟩
  have chain (Z : g.Y) (hr : Relation.ReflTransGen (fun U W => W ∈ B ∧ siteDist U W ≤ 1)
      (g.index y.val) Z) :
      ∃ hZ : Z ∈ B,
        ShiftAgree m.sameGrid g'.fine (displacement P j (origin Z hZ)) (displacement P j y) := by
    induction hr with
    | refl =>
      exact ⟨hy, ShiftAgree.of_eq (same_block_displacement H y _
        (blockOrigin_index H.legal _) j)⟩
    | @tail Y Z _ hYZ ih =>
      obtain ⟨hY, hYdisp⟩ := ih
      let a := origin Y hY
      let b := origin Z hYZ.1
      obtain ⟨v, hv, _, _, he⟩ := exists_offs b.val a.val
      have hshort : v.1.natAbs + v.2.natAbs < g.L * (s - 2) := by
        rw [hv]
        exact (blockOrigin_dist_le H.legal (by
          rw [Bg.PathGeometry.dist_comm]
          exact hYZ.2)).trans_lt (width_lt H.legal.2.1 H.margin)
      have ha : g.index a.val ∈ A := by
        change g.index (blockOrigin g Y) ∈ A
        rw [blockOrigin_index H.legal]
        exact hB hY
      exact ⟨hYZ.1, (offset_displacement H a b ha v hshort he j).trans hYdisp⟩
  obtain ⟨hZ, hz⟩ := chain _ (hc _ hy _ hx)
  exact (ShiftAgree.of_eq (same_block_displacement H (origin _ hZ) x
    (blockOrigin_index H.legal _).symm j)).trans hz

/-- A fine displacement can move an axis only if the block match moves that axis. -/
theorem axisMoved_of_displacement (y : Dom g A s) {j : Fin 2}
    (h : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ displacement P j y ≠ 0) : AxisMoved m j := by
  by_contra hm
  rw [unchanged_displacement H y hm] at h
  exact hm (h.imp_right (fun h' => Or.inl (h'.resolve_right (not_ne_iff.mpr rfl))))

/-- Fine sites near a changed block in a moved axis stay interior to the source cut. -/
theorem interior_of_short (y : Dom g A s) (hy : g.index y.val ∈ A) {x : g.X}
    (hd : siteDist x y.val < g.L * (s - 2)) {j : Fin 2} (hm : AxisMoved m j) :
    1 ≤ (crd x j).val ∧ (crd x j).val + 2 ≤ g.fine := by
  obtain ⟨ha, hb⟩ := source_far H y hy hm
  have hj := (axis_le_siteDist x y.val j).trans_lt
    (hd.trans_le (Nat.mul_le_mul_left _ (show s - 2 ≤ s + 1 by omega)))
  have hval := val_of_near (crd x j) (crd y.val j) hj.le ha (by omega)
  omega

end Lift

end SigmaModel.BlockFineMatch

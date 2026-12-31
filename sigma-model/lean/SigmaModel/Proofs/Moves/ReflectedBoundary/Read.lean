module

public import SigmaModel.Proofs.Moves.ReflectedBoundary.Axes
public import SigmaModel.Proofs.Moves.ReflectedBoundary.Density

/-!
# Pulled-back clamping steps and their local agreements (P2:L1226–1239)
-/

@[expose] public section

namespace SigmaModel.CompactBoundary

open Compact CompactLocalCentres CompactMargins Bg.PathGeometry

noncomputable section

variable {R n m k W : ℕ} [NeZero R]

structure AxisClamp (R m k W : ℕ) [NeZero R] where
  a : ZMod R
  x : ZMod R
  shifted : Bool
  low : Bool
  d : ℕ
  e : ℕ
  depth : d ≤ W
  depth' : e ≤ W
  step : e = d ∨ e = d + 1
  width : W ≤ m
  side : 2 * m + 1 < R

def AxisClamp.read (A : AxisClamp R m k W) (active next : Bool) (i : ZMod R) : ZMod R :=
  let d := if next then A.e else A.d
  if active then clampedAxis A.a m A.shifted A.low d i else clampedHeld A.a m A.low d

def AxisClamp.interval (A : AxisClamp R m k W) : Finset (ZMod R) :=
  axisInterval (doubleStart A.a m A.shifted) (2 * m)

def AxisClamp.marks (A : AxisClamp R m k W) : Finset (ZMod R) :=
  boundaryMarks A.a m A.shifted A.x (k + W)

theorem AxisClamp.marks_card (A : AxisClamp R m k W) :
    A.marks.card ≤ 2 + 2 * (2 * (k + W) + 1) :=
  boundaryMarks_card _ _ _ _ _

theorem AxisClamp.marks_nonempty (A : AxisClamp R m k W) : A.marks.Nonempty := by
  refine ⟨doubleStart A.a m A.shifted, ?_⟩
  simp [AxisClamp.marks, boundaryMarks]

theorem AxisClamp.interval_card (A : AxisClamp R m k W) :
    A.interval.card = 2 * m + 1 :=
  axisInterval_card _ (by have := A.side; omega)

theorem AxisClamp.read_step (A : AxisClamp R m k W) (f t : Bool) (i : ZMod R) :
    (A.read f t i - A.read f t (i + 1)).valMinAbs.natAbs ≤ 1 := by
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
  cases f
  · simp [AxisClamp.read]
  · exact clampedAxis_step _ _ _ _ _ A.side i

theorem AxisClamp.read_move (A : AxisClamp R m k W) (f : Bool) (i : ZMod R) :
    (A.read f false i - A.read f true i).valMinAbs.natAbs ≤ 1 := by
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
  rcases A.step with h | h
  · simp [AxisClamp.read, h]
  · cases f
    · simpa [AxisClamp.read, h] using clampedHeld_move A.a m A.low A.d
    · simpa [AxisClamp.read, h] using clampedAxis_move A.a m A.shifted A.low A.d i

theorem AxisClamp.read_still (A : AxisClamp R m k W) (h : A.e = A.d) (f : Bool) (i : ZMod R) :
    A.read f false i = A.read f true i := by simp [AxisClamp.read, h]

theorem AxisClamp.read_outside (A : AxisClamp R m k W) (t : Bool) (i : ZMod R)
    (hi : i ∉ A.interval) :
    A.read true t i = A.read false t i :=
  clampedAxis_outside _ _ _ _ _ _ (by have := A.side; omega) hi

theorem AxisClamp.near_side (A : AxisClamp R m k W) (i z : ZMod R) (s : ℕ)
    (h : ∀ j ∈ A.marks, s < (j - i).valMinAbs.natAbs)
    (hz : (z - i).valMinAbs.natAbs ≤ s) :
    z ∈ A.interval ↔ i ∈ A.interval := by
  apply interval_side _ _ _ (by have := A.side; omega) _ _ hz
  · apply h; simp [AxisClamp.marks, boundaryMarks]
  · apply h; simp [AxisClamp.marks, boundaryMarks]

theorem AxisClamp.read_avoids (A : AxisClamp R m k W) (t : Bool) (i : ZMod R)
    (hi : i ∈ A.interval) (hm : i ∉ A.marks) :
    k < (A.read true t i - A.x).valMinAbs.natAbs := by
  by_contra! h
  apply hm
  cases t
  · exact clamped_mem_marks _ _ _ _ _ _ _ _ A.depth (A.depth.trans A.width)
      (by have := A.side; omega) hi h
  · exact clamped_mem_marks _ _ _ _ _ _ _ _ A.depth' (A.depth'.trans A.width)
      (by have := A.side; omega) hi h

def readSite (A : Fin 2 → AxisClamp R m k W) (F : Fin 2 → Bool) (t : Bool)
    (z : Site R R) : Site R R :=
  ((A 0).read (F 0) t z.1, (A 1).read (F 1) t z.2)

theorem axis_readSite (A : Fin 2 → AxisClamp R m k W) (F : Fin 2 → Bool) (t : Bool)
    (z : Site R R) (j : Fin 2) :
    axis (readSite A F t z) j = (A j).read (F j) t (axis z j) := by
  fin_cases j <;> rfl

theorem readSite_step (A : Fin 2 → AxisClamp R m k W) (F : Fin 2 → Bool) (t : Bool)
    (z : Site R R) (j : Fin 2) :
    siteDist (readSite A F t z) (readSite A F t (z + step R R j)) ≤ 1 := by
  fin_cases j
  · simpa [readSite, siteDist, step] using (A 0).read_step (F 0) t z.1
  · simpa [readSite, siteDist, step] using (A 1).read_step (F 1) t z.2

theorem readSite_move (A : Fin 2 → AxisClamp R m k W)
    (h : (A 0).e = (A 0).d ∨ (A 1).e = (A 1).d)
    (F : Fin 2 → Bool) (z : Site R R) :
    siteDist (readSite A F false z) (readSite A F true z) ≤ 1 := by
  rcases h with h | h
  · simpa [readSite, siteDist, (A 0).read_still h] using (A 1).read_move (F 1) z.2
  · simpa [readSite, siteDist, (A 1).read_still h] using (A 0).read_move (F 0) z.1

def pullStep (A : Fin 2 → AxisClamp R m k W)
    (h : (A 0).e = (A 0).d ∨ (A 1).e = (A 1).d)
    (F : Fin 2 → Bool) {τ : ℝ} (hτ : 0 < τ) (q : Config (Site R R) n)
    (hq : q ∈ chart (τ / 8)) : ShortStep τ R n where
  old := q ∘ readSite A F false
  new := q ∘ readSite A F true
  old_chart e := by
    change ‖(q (readSite A F false e.1) : Amb n) - q (readSite A F false e.tip)‖ ≤ _
    refine (chord_path q (fun f => (hq f).le) _ _).trans ?_
    have hd := readSite_step A F false e.1 e.2
    have hd' : (siteDist (readSite A F false e.1) (readSite A F false e.tip) : ℝ) ≤ 1 := by
      exact_mod_cast hd
    simpa using mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ τ / 8)
  new_chart e := by
    change ‖(q (readSite A F true e.1) : Amb n) - q (readSite A F true e.tip)‖ ≤ _
    refine (chord_path q (fun f => (hq f).le) _ _).trans ?_
    have hd := readSite_step A F true e.1 e.2
    have hd' : (siteDist (readSite A F true e.1) (readSite A F true e.tip) : ℝ) ≤ 1 := by
      exact_mod_cast hd
    simpa using mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ τ / 8)
  close z := by
    rw [norm_sub_rev]
    refine (chord_path q (fun f => (hq f).le) _ _).trans ?_
    have hd : (siteDist (readSite A F false z) (readSite A F true z) : ℝ) ≤ 1 := by
      exact_mod_cast readSite_move A h F z
    simpa using mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ τ / 8)

end

end SigmaModel.CompactBoundary

module

public import SigmaModel.Defs.Moves.Reflection
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# Coordinate clamping of reflected rectangles (P2:L1226–1239)
-/

@[expose] public section

namespace SigmaModel.CompactBoundary

open Compact Bg.PathGeometry

variable {R : ℕ} [NeZero R]

def foldIndex (m k : ℕ) : ℕ := min k (2 * m - k)

def inputIndex (right : Bool) (m k : ℕ) : ℕ :=
  if right then foldIndex m k else m - foldIndex m k

def clipIndex (low : Bool) (m d i : ℕ) : ℕ :=
  if low then max d i else min (m - d) i

def clampedAxis (a : ZMod R) (m : ℕ) (shifted low : Bool) (d : ℕ)
    (i : ZMod R) : ZMod R :=
  a + (clipIndex low m d
    (inputIndex (returnRight a m) m (i - doubleStart a m shifted).val) : ℕ)

def clampedHeld (a : ZMod R) (m : ℕ) (low : Bool) (d : ℕ) : ZMod R :=
  a + (clipIndex low m d (if returnRight a m then 0 else m) : ℕ)

theorem foldIndex_le (m k : ℕ) : foldIndex m k ≤ m := by
  unfold foldIndex
  omega

theorem inputIndex_le (right : Bool) (m k : ℕ) : inputIndex right m k ≤ m := by
  cases right <;> simp [inputIndex, foldIndex_le]

theorem clipIndex_le (low : Bool) {m d i : ℕ} (hd : d ≤ m) (hi : i ≤ m) :
    clipIndex low m d i ≤ m := by
  cases low <;> simp [clipIndex]; omega

omit [NeZero R] in
theorem clampedAxis_zero (a : ZMod R) (m : ℕ) (shifted low : Bool) :
    clampedAxis a m shifted low 0 = reflectedAxis a m shifted := by
  funext i
  have hi := inputIndex_le (returnRight a m) m (i - doubleStart a m shifted).val
  have hclip : clipIndex low m 0
      (inputIndex (returnRight a m) m (i - doubleStart a m shifted).val) =
      inputIndex (returnRight a m) m (i - doubleStart a m shifted).val := by
    cases low <;> simp [clipIndex, hi]
  unfold clampedAxis reflectedAxis
  rw [hclip]
  by_cases hk : 2 * m < (i - doubleStart a m shifted).val
  · have hk' : foldIndex m (i - doubleStart a m shifted).val = 0 := by
      simp [foldIndex, Nat.sub_eq_zero_of_le hk.le]
    cases hr : returnRight a m <;> simp [hk, inputIndex, hk', held, hr]
  · simp [hk, inputIndex, foldIndex]

omit [NeZero R] in
theorem clampedHeld_zero (a : ZMod R) (m : ℕ) (low : Bool) :
    clampedHeld a m low 0 = held a m := by
  cases hr : returnRight a m <;> cases low <;> simp [clampedHeld, clipIndex, held, hr]

private theorem cast_dist_le (a : ZMod R) (i j : ℕ) :
    ((a + (i : ZMod R)) - (a + (j : ZMod R))).valMinAbs.natAbs ≤
      ((i : ℤ) - j).natAbs := by
  rw [show a + (i : ZMod R) - (a + (j : ZMod R)) =
    (((i : ℤ) - j : ℤ) : ZMod R) by push_cast; abel]
  exact ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)

private theorem foldIndex_succ (m k : ℕ) :
    ((foldIndex m (k + 1) : ℤ) - foldIndex m k).natAbs ≤ 1 := by
  unfold foldIndex
  omega

private theorem clipIndex_lip (low : Bool) (m d i j : ℕ) :
    ((clipIndex low m d i : ℤ) - clipIndex low m d j).natAbs ≤
      ((i : ℤ) - j).natAbs := by
  cases low <;> simp [clipIndex] <;> omega

private theorem clipIndex_step (low : Bool) (m d i : ℕ) :
    ((clipIndex low m (d + 1) i : ℤ) - clipIndex low m d i).natAbs ≤ 1 := by
  cases low <;> simp [clipIndex] <;> omega

theorem clampedAxis_move (a : ZMod R) (m : ℕ) (shifted low : Bool) (d : ℕ)
    (i : ZMod R) :
    (clampedAxis a m shifted low (d + 1) i -
      clampedAxis a m shifted low d i).valMinAbs.natAbs ≤ 1 := by
  unfold clampedAxis
  exact (cast_dist_le _ _ _).trans (clipIndex_step _ _ _ _)

theorem clampedHeld_move (a : ZMod R) (m : ℕ) (low : Bool) (d : ℕ) :
    (clampedHeld a m low (d + 1) - clampedHeld a m low d).valMinAbs.natAbs ≤ 1 := by
  unfold clampedHeld
  exact (cast_dist_le _ _ _).trans (clipIndex_step _ _ _ _)

theorem clampedAxis_step (a : ZMod R) (m : ℕ) (shifted low : Bool) (d : ℕ)
    (hR : 2 * m + 1 < R) (i : ZMod R) :
    (clampedAxis a m shifted low d (i + 1) -
      clampedAxis a m shifted low d i).valMinAbs.natAbs ≤ 1 := by
  let k := (i - doubleStart a m shifted).val
  have hk := ZMod.val_lt (i - doubleStart a m shifted)
  have hnext : (i + 1 - doubleStart a m shifted).val = (k + 1) % R := by
    rw [show i + 1 - doubleStart a m shifted = i - doubleStart a m shifted + 1 by abel,
      ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < R)]
  have hf : ((foldIndex m ((k + 1) % R) : ℤ) - foldIndex m k).natAbs ≤ 1 := by
    by_cases h : k + 1 < R
    · rw [Nat.mod_eq_of_lt h]
      exact foldIndex_succ m k
    · have he : k + 1 = R := by dsimp [k] at *; omega
      rw [he, Nat.mod_self]
      have hz : foldIndex m k = 0 := by
        unfold foldIndex
        dsimp [k] at *
        omega
      rw [hz]
      simp [foldIndex]
  have hi : ((inputIndex (returnRight a m) m ((k + 1) % R) : ℤ) -
      inputIndex (returnRight a m) m k).natAbs ≤ 1 := by
    have h₁ := foldIndex_le m ((k + 1) % R)
    have h₂ := foldIndex_le m k
    cases returnRight a m <;> simp only [inputIndex, Bool.false_eq_true,
      ite_false, ite_true] <;> omega
  unfold clampedAxis
  rw [hnext]
  exact (cast_dist_le _ _ _).trans ((clipIndex_lip _ _ _ _ _).trans hi)

/-- An axis interval, including both endpoints and allowing wrap. -/
def axisInterval (a : ZMod R) (m : ℕ) : Finset (ZMod R) :=
  (Finset.range (m + 1)).image fun (i : ℕ) => a + (i : ZMod R)

theorem axisInterval_mem (a i : ZMod R) {m : ℕ} (hm : m < R) :
    i ∈ axisInterval a m ↔ (i - a).val ≤ m := by
  simp only [axisInterval, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega : j < R)]
    omega
  · intro hi
    refine ⟨(i - a).val, by omega, ?_⟩
    rw [ZMod.natCast_zmod_val]
    abel

omit [NeZero R] in
theorem axisInterval_card (a : ZMod R) {m : ℕ} (hm : m < R) :
    (axisInterval a m).card = m + 1 := by
  rw [axisInterval, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj e
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have h := congrArg ZMod.val (add_left_cancel e)
    rw [ZMod.val_natCast_of_lt (by omega : i < R),
      ZMod.val_natCast_of_lt (by omega : j < R)] at h
    exact h

omit [NeZero R] in
theorem axisInterval_card_le (a : ZMod R) (m : ℕ) :
    (axisInterval a m).card ≤ m + 1 := by
  exact Finset.card_image_le.trans (by simp)

theorem axis_dist_val (i z a : ZMod R) :
    (z - i).valMinAbs.natAbs =
      min (((z - a).val : ℤ) - (i - a).val).natAbs
        (R - (((z - a).val : ℤ) - (i - a).val).natAbs) := by
  have he : z - i = (z - a) - (i - a) := by abel
  rw [he]
  rcases le_total (i - a).val (z - a).val with h | h
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]
    congr 1 <;> omega
  · rw [← neg_sub (i - a) (z - a), ZMod.natAbs_valMinAbs_neg,
      ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]
    congr 1 <;> omega

theorem interval_side (a i z : ZMod R) {m s : ℕ} (hm : m < R)
    (hi₀ : s < (a - i).valMinAbs.natAbs)
    (hi₁ : s < (a + (m : ZMod R) - i).valMinAbs.natAbs)
    (hz : (z - i).valMinAbs.natAbs ≤ s) :
    (z ∈ axisInterval a m ↔ i ∈ axisInterval a m) := by
  rw [axisInterval_mem _ _ hm, axisInterval_mem _ _ hm]
  rw [axis_dist_val i z a] at hz
  rw [axis_dist_val i a a, sub_self, ZMod.val_zero] at hi₀
  rw [axis_dist_val i (a + (m : ZMod R)) a, add_sub_cancel_left,
    ZMod.val_natCast_of_lt hm] at hi₁
  have h₁ := ZMod.val_lt (i - a)
  have h₂ := ZMod.val_lt (z - a)
  omega

omit [NeZero R] in
theorem near_mem_axisInterval (x z : ZMod R) (k : ℕ)
    (h : (z - x).valMinAbs.natAbs ≤ k) :
    z ∈ axisInterval (x - (k : ZMod R)) (2 * k) := by
  let j := ((z - x).valMinAbs + (k : ℤ)).toNat
  have hj : (j : ℤ) = (z - x).valMinAbs + (k : ℤ) := by
    dsimp [j]; omega
  have hj' : j ≤ 2 * k := by omega
  refine Finset.mem_image.mpr ⟨j, by simpa using hj', ?_⟩
  have hcast := congrArg (fun b : ℤ => (b : ZMod R)) hj
  push_cast at hcast
  rw [hcast]
  abel

theorem clip_displacement (low : Bool) {m d i : ℕ} (hd : d ≤ m) (hi : i ≤ m) :
    ((clipIndex low m d i : ℤ) - i).natAbs ≤ d := by
  cases low <;> simp [clipIndex] <;> omega

theorem clampedAxis_displacement (a : ZMod R) (m : ℕ) (shifted low : Bool)
    {d : ℕ} (hd : d ≤ m) (i : ZMod R) :
    (clampedAxis a m shifted low d i - reflectedAxis a m shifted i).valMinAbs.natAbs ≤ d := by
  rw [← clampedAxis_zero a m shifted low]
  unfold clampedAxis
  refine (cast_dist_le _ _ _).trans ?_
  have hi := inputIndex_le (returnRight a m) m (i - doubleStart a m shifted).val
  have he : clipIndex low m 0
      (inputIndex (returnRight a m) m (i - doubleStart a m shifted).val) =
      inputIndex (returnRight a m) m (i - doubleStart a m shifted).val := by
    cases low <;> simp [clipIndex, hi]
  rw [he]
  exact clip_displacement low hd hi

theorem clampedAxis_outside (a i : ZMod R) (m : ℕ) (shifted low : Bool) (d : ℕ)
    (hm : 2 * m < R) (hi : i ∉ axisInterval (doubleStart a m shifted) (2 * m)) :
    clampedAxis a m shifted low d i = clampedHeld a m low d := by
  have hk := not_le.mp ((axisInterval_mem _ _ hm).not.mp hi)
  have hf : foldIndex m (i - doubleStart a m shifted).val = 0 := by
    unfold foldIndex
    omega
  cases hr : returnRight a m <;> simp [clampedAxis, clampedHeld, inputIndex, hr, hf]

def inverseIndex (a y : ZMod R) (m : ℕ) : ℕ :=
  if returnRight a m then (y - a).val else m - (y - a).val

/-- Two preimages per input value, together with the endpoints of the doubled interval. -/
def boundaryMarks (a : ZMod R) (m : ℕ) (shifted : Bool) (x : ZMod R) (K : ℕ) :
    Finset (ZMod R) :=
  let b := doubleStart a m shifted
  let B := axisInterval (x - (K : ZMod R)) (2 * K)
  {b, b + (2 * m : ℕ)} ∪
    (B.image (fun y => b + (inverseIndex a y m : ℕ)) ∪
      B.image (fun y => b + (2 * m - inverseIndex a y m : ℕ)))

omit [NeZero R] in
theorem boundaryMarks_card (a : ZMod R) (m : ℕ) (shifted : Bool) (x : ZMod R) (K : ℕ) :
    (boundaryMarks a m shifted x K).card ≤ 2 + 2 * (2 * K + 1) := by
  unfold boundaryMarks
  refine (Finset.card_union_le _ _).trans ?_
  have h₀ := Finset.card_insert_le (doubleStart a m shifted)
    {doubleStart a m shifted + (2 * m : ℕ)}
  have h₁ := Finset.card_union_le
    ((axisInterval (x - (K : ZMod R)) (2 * K)).image
      (fun y => doubleStart a m shifted + (inverseIndex a y m : ℕ)))
    ((axisInterval (x - (K : ZMod R)) (2 * K)).image
      (fun y => doubleStart a m shifted + (2 * m - inverseIndex a y m : ℕ)))
  have h₂ := (Finset.card_image_le (s := axisInterval (x - (K : ZMod R)) (2 * K))
    (f := fun y => doubleStart a m shifted + (inverseIndex a y m : ℕ))).trans
      (axisInterval_card_le _ _)
  have h₃ := (Finset.card_image_le (s := axisInterval (x - (K : ZMod R)) (2 * K))
    (f := fun y => doubleStart a m shifted + (2 * m - inverseIndex a y m : ℕ))).trans
      (axisInterval_card_le _ _)
  simp only [Finset.card_singleton] at h₀
  omega

theorem reflected_mem_marks (a i x : ZMod R) (m K : ℕ) (shifted : Bool)
    (hm : 2 * m < R) (hi : i ∈ axisInterval (doubleStart a m shifted) (2 * m))
    (h : (reflectedAxis a m shifted i - x).valMinAbs.natAbs ≤ K) :
    i ∈ boundaryMarks a m shifted x K := by
  let b := doubleStart a m shifted
  let k := (i - b).val
  let y := reflectedAxis a m shifted i
  have hk : k ≤ 2 * m := (axisInterval_mem _ _ hm).mp hi
  have hy : y ∈ axisInterval (x - (K : ZMod R)) (2 * K) := near_mem_axisInterval x y K h
  have hindex : inverseIndex a y m = foldIndex m k := by
    have hu := inputIndex_le (returnRight a m) m k
    have hf := foldIndex_le m k
    have he : (y - a).val = inputIndex (returnRight a m) m k := by
      have hy' : y = a + (inputIndex (returnRight a m) m k : ℕ) := by
        simp only [y, reflectedAxis, show ¬2 * m < k by omega, ite_false, inputIndex,
          foldIndex, k, b]
      rw [hy', add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    rw [inverseIndex, he]
    cases returnRight a m <;> simp [inputIndex]; omega
  have hi' : b + (k : ZMod R) = i := by dsimp [k]; rw [ZMod.natCast_zmod_val]; abel
  unfold boundaryMarks
  apply Finset.mem_union_right
  by_cases hkm : k ≤ m
  · apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
    rw [hindex, show foldIndex m k = k by unfold foldIndex; omega]
    exact hi'
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
    rw [hindex, show 2 * m - foldIndex m k = k by unfold foldIndex; omega]
    exact hi'

theorem clamped_mem_marks (a i x : ZMod R) (m k W : ℕ) (shifted low : Bool)
    {d : ℕ} (hd : d ≤ W) (hdm : d ≤ m) (hm : 2 * m < R)
    (hi : i ∈ axisInterval (doubleStart a m shifted) (2 * m))
    (h : (clampedAxis a m shifted low d i - x).valMinAbs.natAbs ≤ k) :
    i ∈ boundaryMarks a m shifted x (k + W) := by
  apply reflected_mem_marks a i x m (k + W) shifted hm hi
  have hdist := clampedAxis_displacement a m shifted low hdm i
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub] at hdist
  have he := dist_triangle (reflectedAxis a m shifted i, (0 : ZMod R))
    (clampedAxis a m shifted low d i, 0) (x, 0)
  simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero] at he
  omega
 
theorem ball_coord_dist (x z : Site R R) (k : ℕ) (hz : z ∈ ball x k) :
    (z.1 - x.1).valMinAbs.natAbs ≤ k ∧ (z.2 - x.2).valMinAbs.natAbs ≤ k := by
  unfold ball square at hz
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_product, Finset.mem_range] at hij
  change ((x.1 - ↑k + ↑i : ZMod R) - x.1).valMinAbs.natAbs ≤ k ∧
    ((x.2 - ↑k + ↑j : ZMod R) - x.2).valMinAbs.natAbs ≤ k
  constructor
  · rw [show x.1 - ↑k + ↑i - x.1 = (0 : ZMod R) + (i : ZMod R) -
      (0 + (k : ZMod R)) by abel]
    exact (cast_dist_le _ _ _).trans (by omega)
  · rw [show x.2 - ↑k + ↑j - x.2 = (0 : ZMod R) + (j : ZMod R) -
      (0 + (k : ZMod R)) by abel]
    exact (cast_dist_le _ _ _).trans (by omega)

private theorem core_of_offsets (a z : Site R R) (m w : ℕ)
    (h₁ : w ≤ (z.1 - a.1).val ∧ (z.1 - a.1).val ≤ m - w)
    (h₂ : w ≤ (z.2 - a.2).val ∧ (z.2 - a.2).val ≤ m - w) :
    z ∈ squareCore a m w := by
  unfold squareCore square
  refine Finset.mem_image.mpr ⟨((z.1 - a.1).val - w, (z.2 - a.2).val - w), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · apply Prod.ext
    · simp only [Prod.fst_add]
      rw [Nat.cast_sub h₁.1, ZMod.natCast_zmod_val]
      abel
    · simp only [Prod.snd_add]
      rw [Nat.cast_sub h₂.1, ZMod.natCast_zmod_val]
      abel

private theorem clamp_avoids (a x z : ZMod R) (m k w : ℕ)
    (hm : 4 * (k + w + 1) ≤ m) (hR : 100 * m ≤ R)
    (hz : (z - x).valMinAbs.natAbs ≤ k)
    (hout : ¬(w ≤ (z - a).val ∧ (z - a).val ≤ m - w)) :
    ∃ low : Bool, ∀ i ≤ m,
      (k : ℕ) < (a + (clipIndex low m (w + 2 * k + 1) i : ℕ) -
        x).valMinAbs.natAbs := by
  let u := (z - a).val
  have hu := ZMod.val_lt (z - a)
  let low : Bool := decide (u < w ∨ R - 2 * k ≤ u)
  refine ⟨low, ?_⟩
  intro i hi
  let j := clipIndex low m (w + 2 * k + 1) i
  have hj : j ≤ m := clipIndex_le low (by omega) hi
  by_contra! h
  change (a + (j : ZMod R) - x).valMinAbs.natAbs ≤ k at h
  have hnear := dist_triangle (a + (j : ZMod R), (0 : ZMod R)) (x, 0) (z, 0)
  simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero] at hnear
  rw [← ZMod.natAbs_valMinAbs_neg (z - x), neg_sub] at hz
  have hnear' : (a + (j : ZMod R) - z).valMinAbs.natAbs ≤ 2 * k := by omega
  rw [axis_dist_val z (a + (j : ZMod R)) a, add_sub_cancel_left,
    ZMod.val_natCast_of_lt (by omega : j < R)] at hnear'
  by_cases hl : u < w ∨ R - 2 * k ≤ u
  · have hlow : low = true := decide_eq_true hl
    have hj' : w + 2 * k + 1 ≤ j := by simp [j, clipIndex, hlow]
    dsimp [u] at hl
    omega
  · have hlow : low = false := decide_eq_false hl
    have hj' : j ≤ m - (w + 2 * k + 1) := by simp [j, clipIndex, hlow]
    dsimp [u] at hl
    omega

theorem boundary_clamp (a x : Site R R) (m k w : ℕ)
    (hm : 4 * (k + w + 1) ≤ m) (hR : 100 * m ≤ R)
    (h : ¬ ball x k ⊆ squareCore a m w) :
    (∃ low : Bool, ∀ i ≤ m, k <
      (a.1 + (clipIndex low m (w + 2 * k + 1) i : ℕ) - x.1).valMinAbs.natAbs) ∨
    (∃ low : Bool, ∀ i ≤ m, k <
      (a.2 + (clipIndex low m (w + 2 * k + 1) i : ℕ) - x.2).valMinAbs.natAbs) := by
  obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp h
  obtain ⟨h₁, h₂⟩ := ball_coord_dist x z k hz
  by_cases h₁' : w ≤ (z.1 - a.1).val ∧ (z.1 - a.1).val ≤ m - w
  · right
    exact clamp_avoids a.2 x.2 z.2 m k w hm hR h₂
      (fun h₂' => hz' (core_of_offsets a z m w h₁' h₂'))
  · left
    exact clamp_avoids a.1 x.1 z.1 m k w hm hR h₁ h₁'

end SigmaModel.CompactBoundary

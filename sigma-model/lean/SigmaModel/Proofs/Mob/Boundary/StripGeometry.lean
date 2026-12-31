module

public import SigmaModel.Proofs.Cost.TraceLow.Geometry
public import SigmaModel.Proofs.Cost.TraceGeometry.Strip
public import SigmaModel.Proofs.Screen.PairScore.Geometry

/-!
# A tiled cover of the boundary strip

L5586–L5592. Cover the observed labels by balls centered at the cells meeting
an aligned strip. The total area budget includes all cells in the aligned strip.
-/

public section

namespace SigmaModel.MobBoundary

open ScreenPairScore

private theorem chart_mem_square {R s : ℕ} {a x : Site R R} :
    x ∈ square a s ↔ ∃ i < s, ∃ j < s, x = a + ((i : ZMod R), (j : ZMod R)) := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

private theorem corner_mem {R v : ℕ} (hv : 0 < v) (a : Site R R) : a ∈ square a v :=
  chart_mem_square.mpr ⟨0, hv, 0, hv, by simp⟩

/-- Tile anchors for any saturated set, with an exact area count. -/
theorem tiled_anchors {R L k : ℕ} [NeZero R] (hL : 2 ≤ L) (hP : L ^ k ∣ R)
    (a : Site R R) (S : Finset (Site R R))
    (hS : ∀ x ∈ S, costCellOf a (L ^ k) x ⊆ S) :
    ∃ T : Finset (Site R R),
      T.biUnion (fun a => square a (L ^ k)) = S ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (square a (L ^ k)) (square b (L ^ k))) ∧
      S.card = T.card * (L ^ k) ^ 2 := by
  classical
  obtain ⟨I, hI, c, hdis, hsub, hcover, hcard⟩ :=
    CostTraceLow.partition_cells hL hP a S hS
  let := hI
  let T := Finset.univ.image c
  have hv : 0 < L ^ k := pow_pos (by omega) _
  have hc : Function.Injective c := by
    intro i j he
    by_contra hn
    exact Finset.disjoint_left.mp (hdis i j hn) (corner_mem hv (c i))
      (he ▸ corner_mem hv (c i))
  refine ⟨T, ?_, ?_, ?_⟩
  · ext x
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a', ⟨i, rfl⟩, hx⟩
      exact hsub i hx
    · intro hx
      obtain ⟨i, hi⟩ := hcover x hx
      exact ⟨c i, ⟨i, rfl⟩, hi⟩
  · intro a' ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hdis i j (fun h => hab (congrArg c h))
  · rw [hcard, Finset.card_image_of_injective _ hc, Finset.card_univ]

private theorem interior_avoids_strip {R s w : ℕ} [NeZero R] (hs : s ≤ R)
    (a : Site R R) {r : ℝ} (hw : 8 * r ≤ (w : ℝ)) {x : Site R R}
    (hx : x ∈ square (a + ((w : ZMod R), (w : ZMod R))) (s - 2 * w)) :
    ¬ (((x - a).1.val : ℝ) + 1 ≤ 8 * r ∨
      (s : ℝ) - (x - a).1.val ≤ 8 * r ∨
      ((x - a).2.val : ℝ) + 1 ≤ 8 * r ∨
      (s : ℝ) - (x - a).2.val ≤ 8 * r) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := chart_mem_square.mp hx
  have hi' : w + i < s := by omega
  have hj' : w + j < s := by omega
  have hval (k : ℕ) (hk : k < s) : ((k : ZMod R)).val = k :=
    ZMod.val_natCast_of_lt (hk.trans_le hs)
  have he : a + ((w : ZMod R), (w : ZMod R)) + ((i : ZMod R), (j : ZMod R)) - a =
      (((w + i : ℕ) : ZMod R), ((w + j : ℕ) : ZMod R)) := by
    ext <;> simp [Nat.cast_add] <;> abel
  rw [he]
  change ¬ (((((w + i : ℕ) : ZMod R).val : ℝ) + 1 ≤ 8 * r) ∨
    (s : ℝ) - ((w + i : ℕ) : ZMod R).val ≤ 8 * r ∨
    (((w + j : ℕ) : ZMod R).val : ℝ) + 1 ≤ 8 * r ∨
    (s : ℝ) - ((w + j : ℕ) : ZMod R).val ≤ 8 * r)
  rw [hval _ hi', hval _ hj']
  simp only [Nat.cast_add]
  have hi'' : (w : ℝ) + i + w < s := by exact_mod_cast (show w + i + w < s by omega)
  have hj'' : (w : ℝ) + j + w < s := by exact_mod_cast (show w + j + w < s by omega)
  push Not
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [show (0 : ℝ) ≤ i by positivity,
    show (0 : ℝ) ≤ j by positivity]

/-- The actual width-eight strip lies in a union of balls of radius one tile side.
The product of the number of balls and the squared tile side is at most (36rs). -/
theorem strip_cover {R L J j : ℕ} [NeZero R] (hR : 3 ≤ R) (hL : 2 ≤ L)
    (hj : j ≤ J) (hd : L ^ J ∣ R) (a : Site R R) {r : ℝ} (hr : 0 < r)
    (hv : (L : ℝ) ^ j ≤ r) :
    let s := L ^ J
    let v := L ^ j
    let Q := square a s
    ∃ U : Finset (Site R R),
      (U.card : ℝ) * (v : ℝ) ^ 2 ≤ 36 * r * s ∧
      ∀ x ∈ Q,
        (((x - a).1.val : ℝ) + 1 ≤ 8 * r ∨
          (s : ℝ) - (x - a).1.val ≤ 8 * r ∨
          ((x - a).2.val : ℝ) + 1 ≤ 8 * r ∨
          (s : ℝ) - (x - a).2.val ≤ 8 * r) →
        ∃ y ∈ U, x ∈ screenBall Q y v := by
  classical
  intro s v Q
  let m := ⌈8 * r / (v : ℝ)⌉₊
  let w := m * v
  let I := square (a + ((w : ZMod R), (w : ZMod R))) (s - 2 * w)
  let S := Q \ I
  have hv₀ : 0 < v := pow_pos (by omega) _
  have hv₁ : 0 < (v : ℝ) := by exact_mod_cast hv₀
  have hdiv : v ∣ s := pow_dvd_pow L hj
  have hsR : s ≤ R := Nat.le_of_dvd (NeZero.pos R) hd
  have hgeom := CostTraceStrip.proof R s v m hR hv₀ hdiv hd a
  change I ⊆ Q ∧ (∀ x ∈ I, costCellOf a v x ⊆ I) ∧
    (∀ x ∈ S, costCellOf a v x ⊆ S) ∧ S.card ≤ 4 * w * s at hgeom
  obtain ⟨U, hU, hdis, hcard⟩ := tiled_anchors hL (hdiv.trans hd) a S hgeom.2.2.1
  have hw₁ : 8 * r ≤ (w : ℝ) := by
    rw [show (w : ℝ) = (m : ℝ) * v by simp [w, Nat.cast_mul]]
    exact (div_le_iff₀ hv₁).mp (Nat.le_ceil _)
  have hw₂ : (w : ℝ) ≤ 9 * r := by
    have hm := Nat.ceil_lt_add_one (show 0 ≤ 8 * r / (v : ℝ) by positivity)
    have h := (mul_lt_mul_of_pos_right hm hv₁).le
    rw [add_mul, div_mul_cancel₀ _ hv₁.ne', one_mul] at h
    have hv' : (v : ℝ) ≤ r := by simpa [v] using hv
    rw [show (w : ℝ) = (m : ℝ) * v by simp [w, Nat.cast_mul]]
    exact h.trans (by linarith)
  refine ⟨U, ?_, ?_⟩
  · have h : (U.card : ℝ) * (v : ℝ) ^ 2 ≤ 4 * (w : ℝ) * s := by
      exact_mod_cast (hcard ▸ hgeom.2.2.2 : U.card * v ^ 2 ≤ 4 * w * s)
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hw₂ (Nat.cast_nonneg s)])
  · intro x hx hs
    have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨hx,
      fun hi => interior_avoids_strip hsR a hw₁ hi hs⟩
    rw [← hU] at hxS
    obtain ⟨y, hy, hx'⟩ := Finset.mem_biUnion.mp hxS
    refine ⟨y, hy, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    exact_mod_cast square_maxDist (corner_mem hv₀ y) hx'

end SigmaModel.MobBoundary


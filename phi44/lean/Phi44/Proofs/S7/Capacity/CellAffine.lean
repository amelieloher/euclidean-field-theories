module

public import Phi44.Proofs.S7.Capacity.BlockChart
public import Phi44.Proofs.S7.Capacity.Taylor
public import Phi44.Proofs.S7.Capacity.Slab
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine approximation in the coordinates of a rectangular cell

Paper lines 1135–1142. The corner of the cell is the base point of
the affine approximation. For a nearby pair use the same lift at
both endpoints by adding a shortest displacement of the pair.
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem capacity_cell_offset_size {lo hi p : Fin 4 → ℕ} {R : ℕ}
    (hlen : ∀ i, hi i - lo i ≤ 2 * R) (hp : p ∈ capacityRectangle lo hi) :
    capacityOffsetSize (fun i => (p i : ℤ) - (lo i : ℤ)) ≤ 8 * (R : ℝ) := by
  have hp' := capacity_mem_rectangle.mp hp
  unfold capacityOffsetSize
  calc
    _ ≤ ∑ _ : Fin 4, (2 * (R : ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      push_cast
      have hh : (lo i : ℝ) ≤ p i := by exact_mod_cast (hp' i).1
      rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      have hh' : p i - lo i ≤ 2 * R := (Nat.sub_le_sub_right (hp' i).2.le _).trans (hlen i)
      have := (show ((p i - lo i : ℕ) : ℝ) ≤ (2 * R : ℕ) by exact_mod_cast hh')
      push_cast [Nat.cast_sub (hp' i).1] at this
      exact this
    _ = _ := by simp; ring

/-- The base point of a cell lies within the chart on which the extension
estimates hold. -/
public theorem capacity_chart_offset_size {b : ℕ} (p : Fin 4 → ℕ) (hp : ∀ i, p i < b) :
    capacityOffsetSize (capacityChartOffset b p) ≤ 4 * (b : ℝ) := by
  unfold capacityOffsetSize
  calc
    _ ≤ ∑ _ : Fin 4, (b : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      simp only [capacityChartOffset, Int.cast_sub, Int.cast_natCast]
      have hp₁ : (p i : ℝ) ≤ b := by exact_mod_cast (hp i).le
      have hb₁ : ((b / 2 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.div_le_self b 2
      exact abs_le.mpr ⟨by linarith only [hb₁, Nat.cast_nonneg (α := ℝ) (p i)],
        by linarith only [hp₁, Nat.cast_nonneg (α := ℝ) (b / 2)]⟩
    _ = _ := by simp

private theorem capacity_offset_size_add (u v : Site) :
    capacityOffsetSize (u + v) ≤ capacityOffsetSize u + capacityOffsetSize v := by
  simp only [capacityOffsetSize, Pi.add_apply, Int.cast_add, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

private theorem capacity_cell_linear_abs (a : Fin 4 → ℝ) (v : Site) :
    |∑ i, a i * (v i : ℝ)| ≤ Real.sqrt (∑ i, a i ^ 2) * capacityOffsetSize v := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [capacityOffsetSize, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ((Real.le_sqrt (abs_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).mpr ?_)
    (abs_nonneg _)
  rw [sq_abs]
  exact single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- A single affine approximation bounds the field on the cell and
the oscillation of all pairs within a prescribed distance of it. -/
public theorem capacity_cell_affine {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (f : TorusField (b * N)) {lo hi : Fin 4 → ℕ}
    {R : ℕ} (hlen : ∀ i, hi i - lo i ≤ 2 * R)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : Site, capacityOffsetSize w ≤ 10 * (R : ℝ) → ∀ k : Fin 4,
      let F (v : Site) := f (capacityOffsetSite b y (capacityChartOffset b lo + v))
      |F (w + Pi.single k 1) - F w - (F (Pi.single k 1) - F 0)| ≤
        A * Real.sqrt (capacityOffsetSize w)) :
    let a (k : Fin 4) := f (capacityChartPoint (b := b) y lo + unitSite k) - f (capacityChartPoint y lo)
    let E := A * (10 * (R : ℝ)) * Real.sqrt (10 * (R : ℝ))
    ∀ p ∈ capacityRectangle lo hi,
      |f (capacityChartPoint (b := b) y p) - f (capacityChartPoint y lo) -
        ∑ k, a k * ((p k : ℝ) - lo k)| ≤ E ∧
      ∀ x', torusDist (capacityChartPoint (b := b) y p) x' ≤ R →
        |f x' - f (capacityChartPoint (b := b) y p)| ≤
          2 * Real.sqrt (∑ k, a k ^ 2) * torusDist (capacityChartPoint (b := b) y p) x' + 2 * E := by
  intro a E p hp
  let F (v : Site) := f (capacityOffsetSite b y (capacityChartOffset b lo + v))
  let v : Site := fun i => (p i : ℤ) - (lo i : ℤ)
  let x := capacityChartPoint (b := b) y p
  have hs : capacityOffsetSize v ≤ 8 * (R : ℝ) := capacity_cell_offset_size hlen hp
  have hv : capacityChartOffset b lo + v = capacityChartOffset b p := by
    funext i
    simp only [capacityChartOffset, Pi.add_apply, v]
    ring
  have hf : F v = f x := by simp only [F, hv, x, capacityChartPoint]
  have h0 : F 0 = f (capacityChartPoint (b := b) y lo) := by simp [F, capacityChartPoint]
  have ha (k : Fin 4) : F (Pi.single k 1) - F 0 = a k := by
    rw [h0]
    change f (capacityOffsetSite b y (capacityChartOffset b lo + Pi.single k 1)) - _ = _
    rw [capacity_offset_add]
    have he : (fun i => ((Pi.single k 1 : Site) i : ZMod (b * N))) = unitSite k := by
      funext i
      by_cases hi : i = k
      · subst i; simp [unitSite]
      · simp [unitSite, Pi.single_eq_of_ne hi]
    rw [he]
    rfl
  have herr (u : Site) (hu : capacityOffsetSize u ≤ 10 * (R : ℝ)) :
      |F u - F 0 - ∑ k, a k * (u k : ℝ)| ≤ E := by
    have hh := capacity_affine_error F 0 u hA hu (fun w hw k => by simpa only [zero_add] using h w hw k)
    simp only [zero_add, ha] at hh
    refine hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hA) (Real.sqrt_le_sqrt hu)
      (Real.sqrt_nonneg _) (by positivity))
  have hs' : capacityOffsetSize v ≤ 10 * (R : ℝ) :=
    hs.trans (by linarith only [Nat.cast_nonneg (α := ℝ) R])
  have he := herr v hs'
  refine ⟨by simpa only [hf, h0, v, Int.cast_sub, Int.cast_natCast] using he, ?_⟩
  intro x' hx'
  let d := capacityDisplacement x x'
  have hd : capacityOffsetSize d ≤ 2 * torusDist x x' := by
    rw [capacity_displacement_size, torusDist1_symm]
    exact torusDist1_le_two_dist _ _
  have hvd : capacityOffsetSize (v + d) ≤ 10 * (R : ℝ) := by
    have ht := capacity_offset_size_add v d
    change torusDist x x' ≤ R at hx'
    linarith only [ht, hs, hd, hx']
  have hf' : F (v + d) = f x' := by
    dsimp only [F]
    rw [← add_assoc, capacity_offset_add, hv]
    change f (x + (fun i => (d i : ZMod (b * N)))) = f x'
    rw [capacity_displacement_add]
  let e (v : Site) := F v - F 0 - ∑ k, a k * (v k : ℝ)
  have heq : f x' - f x = (∑ k, a k * (d k : ℝ)) + (e (v + d) - e v) := by
    simp only [e, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, hf, hf']
    ring
  change |f x' - f x| ≤ _
  rw [heq]
  calc
    _ ≤ |∑ k, a k * (d k : ℝ)| + (|e (v + d)| + |e v|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ Real.sqrt (∑ k, a k ^ 2) * capacityOffsetSize d + (E + E) :=
      add_le_add (capacity_cell_linear_abs a d) (add_le_add (herr _ hvd) he)
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)) le_rfl).trans_eq (by ring)

end Phi44.Proofs

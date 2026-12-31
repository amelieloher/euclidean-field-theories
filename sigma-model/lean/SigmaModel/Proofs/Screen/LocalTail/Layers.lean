module

public import SigmaModel.Proofs.Cluster.Geometry.Distance
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Defs.FormCalc.Laws
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contracted distance and tail iteration for ScreenLocalTail
The cutoff and iteration of L5786–L5797.
-/

public section

open scoped ENat

namespace SigmaModel.ScreenLocalTail

/-- Distance clipped at the layer at which the tail is being estimated. -/
noncomputable def clippedDistance {t w : ℕ} (P D : Finset (Site t w)) (j : ℕ)
    (x : Site t w) : ℝ :=
  (min (screenDistSet P D x) (j : ℕ∞)).toNat

theorem clippedDistance_nonneg {t w : ℕ} (P D : Finset (Site t w)) (j : ℕ) (x : Site t w) :
    0 ≤ clippedDistance P D j x := Nat.cast_nonneg _

theorem clippedDistance_eq_topLayer {t w : ℕ} (P D : Finset (Site t w)) (j : ℕ)
    (x : Site t w) : (j : ℝ) ≤ clippedDistance P D j x ↔
      (j : ℕ∞) ≤ screenDistSet P D x := by
  let d := min (screenDistSet P D x) (j : ℕ∞)
  have hd : d ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt (ENat.natCast_lt_top j))
  change (j : ℝ) ≤ (d.toNat : ℝ) ↔ _
  have he : (j : ℝ) ≤ (d.toNat : ℝ) ↔ (j : ℕ∞) ≤ (d.toNat : ℕ∞) := by
    exact_mod_cast Iff.rfl
  rw [he, ENat.natCast_toNat hd]
  exact le_min_iff.trans (and_iff_left le_rfl)

private theorem clippedDistance_le {t w : ℕ} (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (P D : Finset (Site t w)) (j : ℕ) (x y : Site t w) :
    clippedDistance P D j x ≤ (screenDist P x y : ℝ) + clippedDistance P D j y := by
  have h := (ScreenDistance.proof t w ht hw P D x y y).2.2.2.2.2.2.2
  let d : ℕ∞ := screenDist P x y
  have hmin : min (screenDistSet P D x) (j : ℕ∞) ≤
      d + min (screenDistSet P D y) (j : ℕ∞) := by
    rcases le_total (screenDistSet P D y) (j : ℕ∞) with h' | h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans h
    · rw [min_eq_right h']
      exact (min_le_right _ _).trans (by rw [add_comm]; exact le_self_add)
  have hf (z : Site t w) : min (screenDistSet P D z) (j : ℕ∞) ≠ ⊤ :=
    ne_of_lt ((min_le_right _ _).trans_lt (ENat.natCast_lt_top j))
  have hnat : (min (screenDistSet P D x) (j : ℕ∞)).toNat ≤
      screenDist P x y + (min (screenDistSet P D y) (j : ℕ∞)).toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat (hf x),
      ENat.natCast_toNat (hf y)]
    exact hmin
  unfold clippedDistance
  exact_mod_cast hnat

theorem clippedDistance_source {t w : ℕ} (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (P D : Finset (Site t w)) (j : ℕ) {x : Site t w} (hx : x ∈ D) :
    clippedDistance P D j x = 0 := by
  have h := (ScreenDistance.proof t w ht hw P D x x x).2.2.2.2.2.1 hx
  simp [clippedDistance, h]

theorem clippedDistance_const {t w : ℕ} (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (P D : Finset (Site t w)) (j : ℕ) {x y : Site t w} (hx : x ∈ P) (hy : y ∈ P) :
    clippedDistance P D j x = clippedDistance P D j y := by
  have h₁ := (ScreenDistance.proof t w ht hw P D x y x).2.2.2.2.1.mpr (Or.inr ⟨hx, hy⟩)
  have h₂ := (ScreenDistance.proof t w ht hw P D y x y).2.2.2.2.1.mpr (Or.inr ⟨hy, hx⟩)
  have h := clippedDistance_le ht hw P D j x y
  have h' := clippedDistance_le ht hw P D j y x
  simpa [h₁, h₂, le_antisymm_iff] using And.intro h h'

theorem bond_sum_le_four {t w : ℕ} {X : Finset (Site t w)} (x : X) :
    ∑ y : X, FormCalc.bondCount Subtype.val x y ≤ 4 := by
  classical
  have h (z : Site t w) : (∑ y : X, if y.val = z then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hz : z ∈ X
    · simp only [show ∀ y : X, y.val = z ↔ y = ⟨z, hz⟩ from
          fun y => ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]
    · have hy (y : X) : y.val ≠ z := fun he => hz (he ▸ y.property)
      simp [hy]
  unfold FormCalc.bondCount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin 2, (1 + 1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add (h _) (by
        simpa only [← sub_eq_iff_eq_add, eq_comm] using h (x.val - step t w i))
    _ = 4 := by norm_num

theorem clippedDistance_bond {t w : ℕ} (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (P D X : Finset (Site t w)) (j : ℕ) (x y : X)
    (hxy : FormCalc.bondCount Subtype.val x y ≠ 0) :
    |clippedDistance P D j x - clippedDistance P D j y| ≤ 1 := by
  classical
  have hb : ∃ i : Fin 2, y.val = x.val + step t w i ∨ x.val = y.val + step t w i := by
    by_contra! hn
    apply hxy
    simp [FormCalc.bondCount, (hn _).1, (hn _).2]
  have hd : siteDist x.val y.val ≤ 1 := by
    obtain ⟨i, h | h⟩ := hb
    · simpa only [← h] using Bg.PathGeometry.dist_step_le (x.val, i)
    · simpa only [← h, Bg.PathGeometry.dist_comm] using Bg.PathGeometry.dist_step_le (y.val, i)
  have h₁ := (ScreenDistance.proof t w ht hw P D x y x).2.2.2.1.trans hd
  have h₂ := (ScreenDistance.proof t w ht hw P D y x y).2.2.2.1.trans
    (by simpa only [Bg.PathGeometry.dist_comm] using hd)
  have h := clippedDistance_le ht hw P D j x y
  have h' := clippedDistance_le ht hw P D j y x
  have h₁' : (screenDist P x y : ℝ) ≤ 1 := by exact_mod_cast h₁
  have h₂' : (screenDist P y x : ℝ) ≤ 1 := by exact_mod_cast h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- A cutoff starting at distance `a + 1`, with transition width `4 * h`. -/
noncomputable def layerCutoff (a h r : ℝ) : ℝ := min 1 (max 0 (r - (a + 1)) / (4 * h))

theorem layerCutoff_zero {a h r : ℝ} (hr : r ≤ a + 1) : layerCutoff a h r = 0 := by
  simp [layerCutoff, max_eq_left (sub_nonpos.mpr hr)]

theorem layerCutoff_one {a h r : ℝ} (hh : 1 ≤ h) (hr : a + 5 * h ≤ r) :
    layerCutoff a h r = 1 := by
  have hp : 0 < 4 * h := by linarith
  apply min_eq_left
  apply (le_div_iff₀ hp).2
  exact (by linarith : 1 * (4 * h) ≤ r - (a + 1)).trans (le_max_right _ _)

private theorem abs_min_sub_min (b u v : ℝ) : |min b u - min b v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  have h (u v : ℝ) : min b u - min b v ≤ |u - v| := by
    rw [sub_le_iff_le_add, add_comm |u - v|, ← min_add_add_right]
    exact min_le_min (by simp) (by linarith [le_abs_self (u - v)])
  exact ⟨h u v, by simpa only [abs_sub_comm v u] using h v u⟩

theorem layerCutoff_bond {a h r s : ℝ} (hh : 1 ≤ h) (hrs : |r - s| ≤ 1) :
    |layerCutoff a h r - layerCutoff a h s| ≤ 1 / (4 * h) := by
  have hp : 0 < 4 * h := by linarith
  apply (abs_min_sub_min _ _ _).trans
  rw [← sub_div, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have h (u v : ℝ) : max 0 (u - (a + 1)) - max 0 (v - (a + 1)) ≤ |u - v| := by
    apply (max_sub_max_le_max _ _ _ _).trans
    apply max_le <;> linarith [le_abs_self (u - v), abs_nonneg (u - v)]
  exact (abs_sub_le_iff.mpr ⟨h r s, by simpa only [abs_sub_comm s r] using h s r⟩).trans hrs

theorem layerCutoff_bond_active {a h r s : ℝ} (hrs : |r - s| ≤ 1)
    (hne : layerCutoff a h r ≠ layerCutoff a h s) : a ≤ r ∧ a ≤ s := by
  have h := abs_sub_le_iff.mp hrs
  constructor <;> by_contra! hn <;> apply hne <;>
    rw [layerCutoff_zero (by linarith : r ≤ a + 1),
      layerCutoff_zero (by linarith : s ≤ a + 1)]

theorem tail_iterate {A : ℝ → ℝ} (hA : Antitone A) (hA0 : 0 ≤ A 0)
    {h : ℝ} (hh : 1 ≤ h) (hstep : ∀ a ≥ 0, A (a + 5 * h) ≤ A a / 2) (j : ℕ) :
    A j ≤ 2 * Real.exp (-(Real.log 2 / 5) * j / h) * A 0 := by
  have hp : 0 < 5 * h := by positivity
  let k := ⌊(j : ℝ) / (5 * h)⌋₊
  have hi (m : ℕ) : A ((m : ℝ) * (5 * h)) ≤ (1 / 2 : ℝ) ^ m * A 0 := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      exact (hstep _ (by positivity)).trans (by linarith)
  have hk : (k : ℝ) * (5 * h) ≤ j :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hk' : (j : ℝ) / (5 * h) < k + 1 := Nat.lt_floor_add_one _
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-(Real.log 2 / 5) * j / h) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_nat_mul,
      show (2 : ℝ) * Real.exp (-(Real.log 2 / 5) * j / h) = _ from
        congrArg (fun t => t * Real.exp (-(Real.log 2 / 5) * j / h))
          (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : -(Real.log 2 / 5) * (j : ℝ) / h = -Real.log 2 * ((j : ℝ) / (5 * h)) := by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hk'.le hlog.le]
  exact ((hA hk).trans (hi k)).trans (mul_le_mul_of_nonneg_right he hA0)

end SigmaModel.ScreenLocalTail

module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# Corollary 1.2 of the SHF paper: a grid of disjoint disks in a large disk

Source: `paper-shf/sections/06-fluctuations.tex:204` (Step 1 of the proof of Corollary 1.2: "the
squares `2j + [0,2]²` that lie in `B_q` … their number is at least `q²/8` … the closed unit disks
about the centres of these squares lie in `B_q`").

We use the disks `B̄(3r j, r)`, `j ∈ {-m, …, m}²`: they are pairwise disjoint (the centres are at
distance at least `3r`), so the paper's remark that two touching disks meet in a null set is not
needed, and they lie in `B̄(0, (6m + 1) r)`.

* `gridIdx m`, `center r j`: the grid and its centres; `card_gridIdx`: `(2m + 1)²` disks;
* `sum_measure_le`: the masses of any sub-family of these disks add up to at most the mass of
  the big disk, for any measure on `ℝ² × ℝ²`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF.LargeDisksProof

/-- The grid `{-m, …, m}²`. -/
def gridIdx (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

/-- The centre `3r j` of the disk of index `j`. -/
noncomputable def center (r : ℝ) (j : ℤ × ℤ) : Plane :=
  !₂[3 * r * j.1, 3 * r * j.2]

theorem card_gridIdx (m : ℕ) : (gridIdx m).card = (2 * m + 1) ^ 2 := by
  rw [gridIdx, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

theorem gridIdx_nonempty (m : ℕ) : (gridIdx m).Nonempty := ⟨(0, 0), by simp [gridIdx]⟩

theorem center_apply_zero (r : ℝ) (j : ℤ × ℤ) : center r j 0 = 3 * r * j.1 := by
  simp [center]

theorem center_apply_one (r : ℝ) (j : ℤ × ℤ) : center r j 1 = 3 * r * j.2 := by
  simp [center]

theorem norm_center_le {r : ℝ} (hr : 0 ≤ r) {m : ℕ} {j : ℤ × ℤ} (hj : j ∈ gridIdx m) :
    ‖center r j‖ ≤ 6 * m * r := by
  simp only [gridIdx, Finset.mem_product, Finset.mem_Icc] at hj
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hj
  have ha : |(j.1 : ℝ)| ≤ m := by
    rw [abs_le]; constructor <;> [exact_mod_cast h1; exact_mod_cast h2]
  have hb : |(j.2 : ℝ)| ≤ m := by
    rw [abs_le]; constructor <;> [exact_mod_cast h3; exact_mod_cast h4]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, center_apply_zero, center_apply_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  have hA : |3 * r * (j.1 : ℝ)| ≤ 3 * r * m := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * r)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hB : |3 * r * (j.2 : ℝ)| ≤ 3 * r * m := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * r)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hm : (0 : ℝ) ≤ 3 * r * m := by positivity
  have hA2 : (3 * r * (j.1 : ℝ)) ^ 2 ≤ (3 * r * m) ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hm])
  have hB2 : (3 * r * (j.2 : ℝ)) ^ 2 ≤ (3 * r * m) ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hm])
  nlinarith [sq_nonneg (3 * r * (m : ℝ))]

theorem ball_subset {r : ℝ} (hr : 0 ≤ r) {m : ℕ} {j : ℤ × ℤ} (hj : j ∈ gridIdx m) :
    Metric.closedBall (center r j) r ⊆ Metric.closedBall (0 : Plane) ((6 * m + 1) * r) := by
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  calc dist x 0 ≤ dist x (center r j) + dist (center r j) 0 := dist_triangle _ _ _
    _ ≤ r + 6 * m * r := by
      rw [dist_zero_right]
      exact add_le_add hx (norm_center_le hr hj)
    _ = (6 * m + 1) * r := by ring

theorem one_le_abs_sub {a b : ℤ} (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  have : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.2 h)
  exact_mod_cast this

theorem disjoint_balls {r : ℝ} (hr : 0 < r) {j j' : ℤ × ℤ} (h : j ≠ j') :
    Disjoint (Metric.closedBall (center r j) r) (Metric.closedBall (center r j') r) := by
  refine Metric.closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  have key : 3 * r ≤ ‖center r j - center r j'‖ := by
    rcases ne_or_eq j.1 j'.1 with h1 | h1
    · have := PiLp.norm_apply_le (center r j - center r j') 0
      rw [PiLp.sub_apply, center_apply_zero, center_apply_zero, Real.norm_eq_abs,
        ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * r)] at this
      nlinarith [one_le_abs_sub h1]
    · have h2 : j.2 ≠ j'.2 := fun h2 => h (Prod.ext h1 h2)
      have := PiLp.norm_apply_le (center r j - center r j') 1
      rw [PiLp.sub_apply, center_apply_one, center_apply_one, Real.norm_eq_abs,
        ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * r)] at this
      nlinarith [one_le_abs_sub h2]
  linarith

/-- **The disks of a sub-family of the grid have total mass at most that of the big disk.** -/
theorem sum_measure_le (μ : Measure (Plane × Plane)) {r : ℝ} (hr : 0 < r) {m : ℕ}
    {G : Finset (ℤ × ℤ)} (hG : G ⊆ gridIdx m) :
    ∑ j ∈ G, μ (Metric.closedBall (center r j) r ×ˢ Set.univ) ≤
      μ (Metric.closedBall (0 : Plane) ((6 * m + 1) * r) ×ˢ Set.univ) := by
  rw [← measure_biUnion_finset]
  · refine measure_mono (Set.iUnion₂_subset fun j hj => ?_)
    exact Set.prod_mono (ball_subset hr.le (hG hj)) subset_rfl
  · intro j _ j' _ hne
    exact Set.disjoint_prod.2 (Or.inl (disjoint_balls hr hne))
  · intro j _
    exact measurableSet_closedBall.prod MeasurableSet.univ

end KPZ.SHF.LargeDisksProof

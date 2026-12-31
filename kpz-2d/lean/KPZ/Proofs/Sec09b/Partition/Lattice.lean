module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lattice of squares for the partition estimate

The floor indices in Step 1 of the proof of Lemma 9.19. We use the sum of the two
coordinate distances, which is within a factor of two of the maximum coordinate distance.
-/

open scoped ENNReal

namespace KPZ.Partition

/-- The box index consists of the two coordinate floors. -/
@[expose] public noncomputable def boxIndex (r : ℝ) (x : Plane) : ℤ × ℤ :=
  (⌊x 0 / r⌋, ⌊x 1 / r⌋)

/-- Centre of the square labelled by its lower corner. -/
public noncomputable def boxCenter (r : ℝ) (a : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 fun j => r * ((if j = 0 then (a.1 : ℝ) else a.2) + 1 / 2)

public theorem mem_indexedSquare {r : ℝ} (hr : 0 < r) (x : Plane) :
    x ∈ closedSquare (boxCenter r (boxIndex r x)) r := by
  intro j
  have H (a : ℝ) : |a - r * ((⌊a / r⌋ : ℝ) + 1 / 2)| ≤ r / 2 := by
    have h₁ := (le_div_iff₀ hr).mp (Int.floor_le (a / r))
    have h₂ := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (a / r))
    exact abs_le.2 ⟨by linarith only [h₁], by linarith only [h₂]⟩
  fin_cases j
  · simpa [boxCenter, boxIndex] using H (x 0)
  · simpa [boxCenter, boxIndex] using H (x 1)

/-- Coordinate distance used in the exponential weight. -/
public noncomputable def latticeDistance (a b : ℤ × ℤ) : ℝ :=
  |(a.1 : ℝ) - b.1| + |(a.2 : ℝ) - b.2|

private theorem abs_floor_sub_floor (a b : ℝ) :
    |(⌊a⌋ : ℝ) - ⌊b⌋| ≤ 1 + |a - b| := by
  have h₁ := Int.floor_le a
  have h₂ := Int.floor_le b
  have h₃ := Int.lt_floor_add_one a
  have h₄ := Int.lt_floor_add_one b
  exact abs_le.2 ⟨by linarith only [neg_abs_le (a - b), h₁, h₂, h₃, h₄],
    by linarith only [le_abs_self (a - b), h₁, h₂, h₃, h₄]⟩

public theorem latticeDistance_index_le {r : ℝ} (hr : 0 < r) (x y : Plane) :
    latticeDistance (boxIndex r x) (boxIndex r y) ≤ 2 + 2 * ‖x - y‖ / r := by
  have h (j : Fin 2) : |x j / r - y j / r| ≤ ‖x - y‖ / r := by
    rw [← sub_div, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (PiLp.norm_apply_le (x - y) j) hr.le
  have hh (j : Fin 2) := (abs_floor_sub_floor (x j / r) (y j / r)).trans
    (add_le_add_right (h j) 1)
  calc
    _ ≤ (1 + ‖x - y‖ / r) + (1 + ‖x - y‖ / r) := add_le_add (hh 0) (hh 1)
    _ = _ := by ring

/-- Exponential weight for a move along the lattice. -/
@[expose] public noncomputable def latticeWeight (ζ : ℝ) (a b : ℤ × ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(ζ * latticeDistance a b)))

public theorem latticeWeight_triangle {ζ : ℝ} (hζ : 0 ≤ ζ) (a b c : ℤ × ℤ) :
    latticeWeight ζ a b * latticeWeight ζ b c ≤ latticeWeight ζ a c := by
  rw [latticeWeight, latticeWeight, latticeWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [← neg_add, ← mul_add, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ hζ
  unfold latticeDistance
  linarith only [abs_sub_le (a.1 : ℝ) b.1 c.1, abs_sub_le (a.2 : ℝ) b.2 c.2]

public theorem latticeWeight_le_one {ζ : ℝ} (hζ : 0 ≤ ζ) (a b : ℤ × ℤ) :
    latticeWeight ζ a b ≤ 1 := by
  rw [latticeWeight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (mul_nonneg hζ (by unfold latticeDistance; positivity))))

public theorem latticeWeight_self (ζ : ℝ) (a : ℤ × ℤ) : latticeWeight ζ a a = 1 := by
  simp [latticeWeight, latticeDistance]

private theorem tsum_one_coord {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) :
    ∑' a : ℤ, ENNReal.ofReal (Real.exp (-(ζ * |(a : ℝ)|))) ≤ ENNReal.ofReal (4 / ζ) := by
  let q := Real.exp (-ζ)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hζ)
  have hqbound : 1 - q ≥ ζ / 2 := by
    have h₀ : q ≤ (1 + ζ)⁻¹ := by
      rw [show q = (Real.exp ζ)⁻¹ from Real.exp_neg ζ]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ζ])
    rw [← one_div] at h₀
    have hprod := (le_div_iff₀ (by positivity : 0 < 1 + ζ)).mp h₀
    nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hζ₁) (sub_nonneg.mpr hq₁.le), hζ.le]
  have hgeom : ∑' n : ℕ, ENNReal.ofReal (q ^ n) = ENNReal.ofReal ((1 - q)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_of_lt_one hq.le hq₁),
      tsum_geometric_of_lt_one hq.le hq₁]
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  have he (n : ℕ) : Real.exp (-(ζ * (n : ℝ))) = q ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(ζ * |((Int.ofNat n : ℤ) : ℝ)|)))) +
      (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(ζ * |((Int.negSucc n : ℤ) : ℝ)|)))) ≤ _
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), he, Int.cast_negSucc, abs_neg]
  calc
    _ ≤ (∑' n : ℕ, ENNReal.ofReal (q ^ n)) + (∑' n : ℕ, ENNReal.ofReal (q ^ n)) := by
      exact add_le_add_right (ENNReal.tsum_le_tsum fun n =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq.le hq₁.le (Nat.le_succ n))) _
    _ = ENNReal.ofReal ((1 - q)⁻¹ + (1 - q)⁻¹) := by
      rw [hgeom, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have h := inv_anti₀ (by positivity : 0 < ζ / 2) hqbound
      rw [inv_div] at h
      convert add_le_add h h using 1
      ring)

public theorem latticeWeight_row (ζ : ℝ) (a : ℤ × ℤ) :
    ∑' b, latticeWeight ζ a b = ∑' b, latticeWeight ζ (0, 0) b := by
  rw [← (Equiv.addLeft a).tsum_eq]
  congr 1
  funext b
  simp [latticeWeight, latticeDistance]

public theorem latticeWeight_sum_le {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) :
    ∑' b, latticeWeight ζ (0, 0) b ≤ ENNReal.ofReal ((4 / ζ) ^ 2) := by
  let f (z : ℤ) := ENNReal.ofReal (Real.exp (-(ζ * |(z : ℝ)|)))
  have he (b : ℤ × ℤ) : latticeWeight ζ (0, 0) b = f b.1 * f b.2 := by
    simp only [latticeWeight, latticeDistance, Int.cast_zero, zero_sub, abs_neg, mul_add, neg_add]
    change ENNReal.ofReal (Real.exp (-(ζ * |(b.1 : ℝ)|) + -(ζ * |(b.2 : ℝ)|))) = _
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [he]
  rw [ENNReal.tsum_prod']
  change (∑' a : ℤ, ∑' b : ℤ, f a * f b) ≤ _
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ← sq, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left' (tsum_one_coord hζ hζ₁) 2

end KPZ.Partition

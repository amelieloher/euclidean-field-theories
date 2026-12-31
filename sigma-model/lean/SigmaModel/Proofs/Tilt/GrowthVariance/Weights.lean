module

public import SigmaModel.Defs.Tilt.Gain
public import SigmaModel.Proofs.Compact.Force.Geometry
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sums with the weight of the edge cost, for TiltGrowthVariance, P2:L5465–5475

The weight `(1 + dist)^(-5)` has uniformly bounded mass, it absorbs an exponential weight, and
its restriction to the blocks of a grid is controlled by the same weight on the coarse grid.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact

/-- The weight of the edge cost. -/
@[expose] noncomputable def weight {R : ℕ} (x y : Site R R) : ℝ :=
  (1 + (siteDist x y : ℝ)) ^ (-5 : ℝ)

theorem weight_nonneg {R : ℕ} (x y : Site R R) : 0 ≤ weight x y :=
  Real.rpow_nonneg (by positivity) _

theorem weight_pos {R : ℕ} (x y : Site R R) : 0 < weight x y :=
  Real.rpow_pos_of_pos (by positivity) _

theorem weight_le_one {R : ℕ} (x y : Site R R) : weight x y ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)

theorem weight_eq_inv {R : ℕ} (x y : Site R R) :
    weight x y = ((1 + (siteDist x y : ℝ)) ^ 5)⁻¹ := by
  rw [weight, Real.rpow_neg (by positivity)]
  norm_cast

/-- The weight has bounded mass on all periods. -/
theorem sum_weight_le : ∃ S : ℝ, 0 < S ∧ ∀ (R : ℕ) [NeZero R] (o : Site R R),
    ∑ y, weight o y ≤ S := by
  have hs : 0 ≤ ∑' r : ℕ, (1 + (r : ℝ)) ^ (-5 + 1 : ℝ) :=
    tsum_nonneg fun r => Real.rpow_nonneg (by positivity) _
  refine ⟨4 * (∑' r : ℕ, (1 + (r : ℝ)) ^ (-5 + 1 : ℝ)) + 1, by linarith, fun R _ o => ?_⟩
  have h := (Tools.sum_poly_graphDist (p := -5) (by norm_num) (Periods.square R R) o).2
  have he (y : Site R R) : (Periods.square R R).graphDist o y = siteDist o y :=
    SquareTorus.graphDist_eq o y
  rw [tsum_fintype] at h
  simp only [he] at h
  exact h.trans (le_add_of_nonneg_right zero_le_one)

/-- An exponential weight is bounded by the polynomial one. -/
theorem exists_exp_le_weight {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ} (x y : Site R R),
      Real.exp (-a * siteDist x y) ≤ C * weight x y := by
  refine ⟨(Nat.factorial 5 : ℝ) * (a⁻¹) ^ 5 * Real.exp a, by positivity, fun x y => ?_⟩
  set t : ℝ := 1 + (siteDist x y : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have h := Real.pow_div_factorial_le_exp (a * t) (by positivity) 5
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [weight_eq_inv, ← ht, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : Real.exp (-a * siteDist x y) * Real.exp (a * t) = Real.exp a := by
    rw [← Real.exp_add, ht]
    ring_nf
  have h1 : t ^ 5 ≤ (a⁻¹) ^ 5 * (Real.exp (a * t) * (Nat.factorial 5 : ℝ)) := by
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    exact h
  calc Real.exp (-a * siteDist x y) * t ^ 5
      ≤ Real.exp (-a * siteDist x y) *
          ((a⁻¹) ^ 5 * (Real.exp (a * t) * (Nat.factorial 5 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = (Nat.factorial 5 : ℝ) * (a⁻¹) ^ 5 *
          (Real.exp (-a * siteDist x y) * Real.exp (a * t)) := by ring
    _ = _ := by rw [he]

/-- Convolution with an exponential keeps the power five. -/
theorem exists_weight_conv {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (o z : Site R R),
      ∑ y, weight o y * Real.exp (-a * siteDist y z) ≤ C * weight o z := by
  obtain ⟨C, hC, h⟩ := CompactForce.radial_moment a ha 5
  refine ⟨C, hC, fun R _ o z => ?_⟩
  have hterm (y : Site R R) : weight o y * Real.exp (-a * siteDist y z) ≤
      weight o z * ((1 + (siteDist z y : ℝ)) ^ 5 * Real.exp (-a * siteDist z y)) := by
    have hsym : siteDist y z = siteDist z y := Bg.PathGeometry.dist_comm _ _
    rw [hsym]
    have htri : (1 + (siteDist o z : ℝ)) ≤
        (1 + (siteDist o y : ℝ)) * (1 + (siteDist z y : ℝ)) := by
      have h1 := Bg.PathGeometry.dist_triangle o y z
      rw [hsym] at h1
      have h2 : (siteDist o z : ℝ) ≤ siteDist o y + siteDist z y := by exact_mod_cast h1
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (siteDist o y))
        (Nat.cast_nonneg (α := ℝ) (siteDist z y))]
    have h3 : weight o y ≤ weight o z * (1 + (siteDist z y : ℝ)) ^ 5 := by
      rw [weight_eq_inv, weight_eq_inv, inv_mul_eq_div,
        inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
        one_le_div (by positivity), mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) htri 5
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [← Finset.mul_sum, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h R z) (weight_nonneg _ _)

/-- A function of the block label, summed with the fine weight, is controlled by the coarse
weight. -/
theorem sum_weight_index_le (g : Grid) (hg : g.Legal) (x0 : g.X) (f : g.Y → ℝ)
    (hf : ∀ Y, 0 ≤ f Y) :
    ∑ x, weight x0 x * f (g.index x) ≤
      ((g.L : ℝ) + 1) ^ 2 * ∑ Y, weight (g.index x0) Y * f Y := by
  classical
  have h1 : ∑ x, weight x0 x * f (g.index x) ≤
      ∑ x, weight (g.index x0) (g.index x) * f (g.index x) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hf _)
    have hd : (siteDist (g.index x0) (g.index x) : ℝ) ≤ siteDist x0 x := by
      exact_mod_cast CompactForce.index_dist_le g hg x0 x
    rw [weight, weight]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  refine h1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := g.index) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => g.index x = Y),
      weight (g.index x0) (g.index x) * f (g.index x) =
      ((Finset.univ.filter fun x => g.index x = Y).card : ℝ) *
        (weight (g.index x0) Y * f Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (weight_nonneg _ _) (hf _))
  have h3 : (Finset.univ.filter fun x => g.index x = Y).card ≤ (g.L + 1) ^ 2 :=
    CompactMargins.block_card g hg Y
  exact_mod_cast h3

end SigmaModel.TiltGrowthVariance

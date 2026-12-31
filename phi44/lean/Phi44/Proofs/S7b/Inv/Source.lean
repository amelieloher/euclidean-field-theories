module

public import Phi44.Defs.S7.Capacity
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.BlockGeometry
import Mathlib.Analysis.MeanInequalities

/-! The one-site multiplier and the uniform source bound (paper, lines 1302–1306). -/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The multiplier of (e.onesite), centered at the source for the exponential
and at the observation site for the power. -/
@[expose] public noncomputable def invSiteWeight (b : ℕ) {n : ℕ} (c₀ ζ : ℝ)
    (x : TorusSite (b * n)) (y : TorusSite n) (z : TorusSite (b * n)) : ℝ :=
  Real.exp (c₀ * torusDist z (scaleSite b y) / b) *
    (1 + b / (1 + torusDist z x)) ^ ζ

omit [NeZero b] [NeZero n] in
public theorem invSiteWeight_pos (c₀ ζ : ℝ) (x : TorusSite (b * n)) (y : TorusSite n)
    (z : TorusSite (b * n)) : 0 < invSiteWeight b c₀ ζ x y z := by
  have := coercive_dist_nonneg z x
  unfold invSiteWeight
  positivity

public theorem invSiteWeight_isMultiplier {c₀ ζ : ℝ} (hc₀ : 0 ≤ c₀) (hζ : 0 ≤ ζ)
    (x : TorusSite (b * n)) (y : TorusSite n) : IsMultiplier b c₀ ζ (invSiteWeight b c₀ ζ x y) := by
  refine ⟨fun z => c₀ * torusDist z (scaleSite b y) / b, ζ, x, ?_, hζ, le_rfl, fun _ => rfl⟩
  intro u v
  rw [show c₀ * torusDist u (scaleSite b y) / b - c₀ * torusDist v (scaleSite b y) / b =
    c₀ * (torusDist u (scaleSite b y) - torusDist v (scaleSite b y)) / b by ring,
    abs_div, abs_mul, abs_of_nonneg hc₀, abs_of_nonneg (show (0 : ℝ) ≤ b from Nat.cast_nonneg _)]
  gcongr
  exact coercive_dist_increment _ _ _

private theorem inv_block_card (hb : Odd b) (y : TorusSite n) :
    ((univ.filter (inBlock b y)).card : ℝ) = (b : ℝ) ^ 4 := by
  have h := congrFun (congrFun (blockAvgMulTranspose b hb n) y) y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAvg, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  have h' : (∑ z with inBlock b y z, ((b : ℝ) ^ 3)⁻¹ * ((b : ℝ) ^ 3)⁻¹) =
      ((b : ℝ) ^ 2)⁻¹ := by
    rw [sum_filter]
    simpa only [apply_ite₂ (· * ·) (inBlock b y _) _ _ _ _, mul_zero] using h
  rw [sum_const, nsmul_eq_mul] at h'
  have hb₀ : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  field_simp [hb₀] at h'
  linear_combination h'

private theorem inv_block_inverse_sq_sum (hb : Odd b) (x : TorusSite (b * n)) (y : TorusSite n) :
    ∑ z with inBlock b y z, (1 + torusDist z x)⁻¹ ^ 2 ≤ 4100 * (b : ℝ) ^ 2 := by
  let S := univ.filter (inBlock b y)
  let A := univ.filter fun z => torusDist1 x z ≤ b
  let f (z : TorusSite (b * n)) := (1 + (torusDist1 x z : ℝ))⁻¹ ^ 2
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hcompare (z : TorusSite (b * n)) : (1 + torusDist z x)⁻¹ ^ 2 ≤ 4 * f z := by
    have hz := torusDist1_le_two_dist x z
    rw [coercive_dist_comm x z] at hz
    have hd := coercive_dist_nonneg z x
    have hinv : (1 + torusDist z x)⁻¹ ≤ 2 * (1 + (torusDist1 x z : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv]
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
    convert pow_le_pow_left₀ (by positivity) hinv 2 using 1
    dsimp [f]
    ring
  have hnear : ∑ z ∈ S ∩ A, f z ≤ 1024 * (b : ℝ) ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity).trans ?_
    refine (torusDist1_ball_inv_sq_sum b x).trans ?_
    have h := pow_le_pow_left₀ (show 0 ≤ (b : ℝ) + 1 by positivity)
      (show (b : ℝ) + 1 ≤ 2 * b by linarith) 2
    nlinarith only [h]
  have hfar : ∑ z ∈ S \ A, f z ≤ (b : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _z ∈ S \ A, (b : ℝ)⁻¹ ^ 2 := by
        apply sum_le_sum
        intro z hz
        have h : b < torusDist1 x z := by
          simpa [A] using (mem_sdiff.mp hz).2
        have h' : (b : ℝ) ≤ torusDist1 x z := by exact_mod_cast h.le
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hb₀ (by linarith)) 2
      _ ≤ ∑ _z ∈ S, (b : ℝ)⁻¹ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, inv_block_card hb y]
        field_simp
  calc
    _ ≤ 4 * ∑ z ∈ S, f z := by rw [mul_sum]; exact sum_le_sum fun z _ => hcompare z
    _ = 4 * ((∑ z ∈ S ∩ A, f z) + ∑ z ∈ S \ A, f z) := by
      rw [sum_inter_add_sum_sdiff]
    _ ≤ _ := by linarith only [hnear, hfar]

/-- Uniform counting `L^(4/3)` bound for the weighted column of the block average. -/
public theorem inv_weighted_source_bound (hb : Odd b) {c₀ ζ : ℝ} (hc₀ : c₀ ≤ 1) (hζ : ζ ≤ 1)
    (x : TorusSite (b * n)) (y : TorusSite n) :
    (∑ z, |invSiteWeight b c₀ ζ x y z * (blockAvg b n)ᵀ z y| ^ (4 / 3 : ℝ)) ^
        (3 / 4 : ℝ) ≤ (Real.exp (4 / 3) * 8202) ^ (3 / 4 : ℝ) := by
  classical
  let ρ := invSiteWeight b c₀ ζ x y
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hpoint (z : TorusSite (b * n)) (hz : inBlock b y z) :
      ρ z ^ (4 / 3 : ℝ) ≤
        Real.exp (4 / 3) * (2 + 2 * (b : ℝ) ^ 2 * (1 + torusDist z x)⁻¹ ^ 2) := by
    let a := (b : ℝ) / (1 + torusDist z x)
    have hd := coercive_dist_nonneg z (scaleSite b y)
    have hx := coercive_dist_nonneg z x
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have he : c₀ * torusDist z (scaleSite b y) / b ≤ 1 := by
      apply (div_le_iff₀ hb₀).2
      calc
        _ ≤ 1 * torusDist z (scaleSite b y) := mul_le_mul_of_nonneg_right hc₀ hd
        _ ≤ _ := by simpa only [one_mul] using coercive_block_radius y z hz
    change (Real.exp _ * (1 + a) ^ ζ) ^ (4 / 3 : ℝ) ≤ _
    rw [Real.mul_rpow (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _),
      ← Real.exp_mul, ← Real.rpow_mul (by positivity)]
    gcongr
    · exact (mul_le_mul_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans_eq (one_mul _)
    · calc
        (1 + a) ^ (ζ * (4 / 3 : ℝ)) ≤ (1 + a) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (1 + a) ^ (2 : ℕ) := by norm_num
        _ ≤ _ := by
          rw [mul_assoc, show (b : ℝ) ^ 2 * (1 + torusDist z x)⁻¹ ^ 2 = a ^ 2 by simp [a, div_eq_mul_inv, mul_pow]]
          nlinarith only [sq_nonneg (a - 1)]
  have hs : ∑ z with inBlock b y z, ρ z ^ (4 / 3 : ℝ) ≤ Real.exp (4 / 3) * 8202 * (b : ℝ) ^ 4 := by
    calc
      _ ≤ ∑ z with inBlock b y z,
          Real.exp (4 / 3) * (2 + 2 * (b : ℝ) ^ 2 * (1 + torusDist z x)⁻¹ ^ 2) :=
        sum_le_sum fun z hz => hpoint z (mem_filter.mp hz).2
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, inv_block_card hb y]
        have hh := inv_block_inverse_sq_sum hb x y
        calc
          _ ≤ Real.exp (4 / 3) * ((b : ℝ) ^ 4 * 2 + 2 * (b : ℝ) ^ 2 * (4100 * (b : ℝ) ^ 2)) := by gcongr
          _ = _ := by ring
  have hr : (((b : ℝ) ^ 3)⁻¹) ^ (4 / 3 : ℝ) = ((b : ℝ) ^ 4)⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hb₀.le]
    norm_num
  have hsum : (∑ z, |ρ z * (blockAvg b n)ᵀ z y| ^ (4 / 3 : ℝ)) =
      ((b : ℝ) ^ 4)⁻¹ * ∑ z with inBlock b y z, ρ z ^ (4 / 3 : ℝ) := by
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro z _
    rw [Matrix.transpose_apply, blockAvg, Matrix.of_apply]
    split_ifs with hz
    · rw [abs_of_nonneg (mul_nonneg (invSiteWeight_pos c₀ ζ x y z).le (by positivity)),
        Real.mul_rpow (invSiteWeight_pos c₀ ζ x y z).le (by positivity), hr, mul_comm]
    · simp
  rw [hsum]
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg (invSiteWeight_pos c₀ ζ x y _).le _)) ?_ (by norm_num)
  calc
    _ ≤ ((b : ℝ) ^ 4)⁻¹ * (Real.exp (4 / 3) * 8202 * (b : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp [hb₀.ne']

end Phi44.Proofs

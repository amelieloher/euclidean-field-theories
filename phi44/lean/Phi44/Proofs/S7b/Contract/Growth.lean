module

public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.BlockGeometry
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Block exponential sums and the growth estimate at paper lines 1213–1215. -/

open Finset Real

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Comparison of scaled Euclidean distances, using graph distance on both tori. -/
public theorem contract_scaled_dist_le (p q : TorusSite n) :
    (b : ℝ) * torusDist p q ≤ 2 * torusDist (scaleSite b p) (scaleSite b q) := by
  calc
    _ ≤ (b : ℝ) * torusDist1 p q :=
      mul_le_mul_of_nonneg_left (torusDist_le_dist1 p q) (Nat.cast_nonneg _)
    _ = (torusDist1 (scaleSite b p) (scaleSite b q) : ℝ) := by
      rw [torusDist1_scaleSite, Nat.cast_mul]
    _ ≤ _ := torusDist1_le_two_dist _ _

private theorem near_center (u : TorusSite (b * n)) :
    ∃ p : TorusSite n, torusDist u (scaleSite b p) ≤ 4 * (b : ℝ) := by
  let p : TorusSite n := fun i => ((u i).val / b : ℕ)
  have hc (i : Fin 4) : cdist (u i) (scaleSite b p i) ≤ b := by
    have hdiv : (u i).val / b < n :=
      (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr (by simpa only [Nat.mul_comm n b] using ZMod.val_lt (u i))
    have hrem := Nat.mod_lt (u i).val (NeZero.pos b)
    have he : u i - scaleSite b p i = (((u i).val % b : ℕ) : ZMod (b * n)) := by
      simp only [scaleSite, p, ZMod.val_natCast_of_lt hdiv]
      have hv : u i = (((u i).val % b + b * ((u i).val / b) : ℕ) : ZMod (b * n)) := by
        rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
      conv_lhs => lhs; rw [hv]
      push_cast
      ring
    unfold cdist
    rw [he, ZMod.val_natCast_of_lt (hrem.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos n)))]
    exact (min_le_left _ _).trans hrem.le
  refine ⟨p, (torusDist_le_dist1 _ _).trans ?_⟩
  rw [torusDist1, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 4, (b : ℝ) := sum_le_sum fun i _ => Nat.cast_le.mpr (hc i)
    _ = _ := by simp

/-- Two uniform bounds for the mass of the exponential in line 1213. -/
public theorem contract_block_mass {a : ℝ} (ha : 0 < a) (u : TorusSite (b * n)) :
    exp (-4 * a) ≤ ∑ y : TorusSite n, exp (-a * torusDist u (scaleSite b y) / b) ∧
    (∑ y : TorusSite n, exp (-a * torusDist u (scaleSite b y) / b)) ≤
      exp (4 * a) * coerciveExpMass (a / 2) := by
  obtain ⟨p, hp⟩ := near_center u
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  constructor
  · refine (exp_le_exp.mpr ?_).trans
      (single_le_sum (f := fun y => exp (-a * torusDist u (scaleSite b y) / b))
        (fun _ _ => exp_nonneg _) (mem_univ p))
    apply (le_div_iff₀ hb).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hp ha.le]
  · calc
      _ ≤ ∑ y : TorusSite n, exp (4 * a) * exp (-(a / 2) * torusDist p y) := by
        apply sum_le_sum
        intro y _
        rw [← exp_add]
        apply exp_le_exp.mpr
        apply (div_le_iff₀ hb).mpr
        have h := contract_scaled_dist_le (b := b) p y
        have ht := coercive_dist_triangle (scaleSite b p) u (scaleSite b y)
        rw [coercive_dist_comm (scaleSite b p) u] at ht
        nlinarith only [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left ht (by norm_num))) ha.le,
          mul_le_mul_of_nonneg_left hp ha.le]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ (half_pos ha) p) (exp_nonneg _)

private theorem exp_weighted_average {ι : Type*} [Fintype ι] (q f : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < ∑ i, q i) :
    exp ((∑ i, q i * f i) / (∑ i, q i)) ≤
      (∑ i, q i * exp (f i)) / (∑ i, q i) := by
  let M := ∑ i, q i
  have hs : ∑ i, q i / M = 1 := by rw [← sum_div, div_self hm.ne']
  have h := convexOn_exp.map_sum_le (w := fun i => q i / M) (p := f)
    (fun i _ => div_nonneg (hq i) hm.le) hs (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] using h

/-- Jensen's inequality for the growth factor in line 1213. -/
public theorem contract_exp_growth {a ζ Cbar : ℝ} (ha : 0 < a) (hC : 0 ≤ Cbar)
    (hsmall : Cbar * (b : ℝ) ^ (-ζ) * (exp (4 * a) * coerciveExpMass (a / 2)) ≤ 1)
    (z : TorusField (b * n)) (z' : TorusField n)
    (hz : ∀ u, |z u| ≤ Cbar * (1 + (b : ℝ) ^ (-ζ) *
      ∑ y, exp (-a * torusDist u (scaleSite b y) / b) * |z' y|))
    (u : TorusSite (b * n)) :
    exp |z u| ≤ exp (Cbar + 4 * a) *
      ∑ y, exp (-a * torusDist u (scaleSite b y) / b + |z' y|) := by
  let q (y : TorusSite n) := exp (-a * torusDist u (scaleSite b y) / b)
  let M := ∑ y, q y
  let s := ∑ y, q y * |z' y|
  have hm := contract_block_mass ha u
  have hM : 0 < M := (exp_pos _).trans_le hm.1
  have hs : 0 ≤ s := sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (abs_nonneg _)
  have hcoef : Cbar * (b : ℝ) ^ (-ζ) ≤ 1 / M := by
    apply (le_div_iff₀ hM).mpr
    exact (mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans hsmall
  have hzs : |z u| ≤ Cbar + s / M := by
    have h := mul_le_mul_of_nonneg_right hcoef hs
    change |z u| ≤ Cbar + s / M
    have hzu : |z u| ≤ Cbar * (1 + (b : ℝ) ^ (-ζ) * s) := hz u
    rw [one_div_mul_eq_div] at h
    linarith only [h, hzu]
  calc
    _ ≤ exp Cbar * exp (s / M) := by rw [← exp_add]; exact exp_le_exp.mpr hzs
    _ ≤ exp Cbar * ((∑ y, q y * exp |z' y|) / M) :=
      mul_le_mul_of_nonneg_left (exp_weighted_average q (fun y => |z' y|) (fun _ => exp_nonneg _) hM)
        (exp_nonneg _)
    _ ≤ _ := by
      rw [exp_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
      calc
        _ ≤ (∑ y, q y * exp |z' y|) / exp (-4 * a) :=
          div_le_div_of_nonneg_left (sum_nonneg fun _ _ => by positivity) (exp_pos _) hm.1
        _ = _ := by
          rw [div_eq_mul_inv, ← exp_neg]
          simp only [q, ← exp_add, neg_mul, neg_neg]
          ring

end Phi44.Proofs

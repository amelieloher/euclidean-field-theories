module

public import Phi44.Proofs.S7b.Cond.Norm
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Coercive.Multiplier
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! The distance multipliers and block dual norms of Proposition 7.9(iii),
paper lines 1275–1277. -/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {N b n : ℕ} [NeZero N] [NeZero b] [NeZero n]

/-- The radial multiplier, with either sign of the exponential. -/
@[expose] public noncomputable def condRadial (b : ℕ) {N : ℕ} (a s : ℝ)
    (x : TorusSite N) (z : TorusSite N) : ℝ :=
  Real.exp (a * torusDist z x / b) * (1 + b / (1 + torusDist z x)) ^ s

omit [NeZero b] in
public theorem condRadial_multiplier {a c₀ s ζ : ℝ} (ha : |a| ≤ c₀)
    (hs : 0 ≤ s) (hζ : s ≤ ζ) (x : TorusSite N) :
    IsMultiplier b c₀ ζ (condRadial b a s x) := by
  refine ⟨fun z => a * torusDist z x / b, s, x, fun z w => ?_, hs, hζ, fun _ => rfl⟩
  rw [← sub_div, ← mul_sub, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ b by positivity), abs_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul ha (coercive_dist_increment z w x) (abs_nonneg _) ((abs_nonneg _).trans ha))
    (Nat.cast_nonneg b)

omit [NeZero N] [NeZero b] in
public theorem cond_multiplier_pos {c₀ ζ : ℝ} {ρ : TorusField N} (h : IsMultiplier b c₀ ζ ρ) (x : TorusSite N) :
    0 < ρ x := by
  obtain ⟨ψ, s, o, _, _, _, he⟩ := h
  rw [he x]
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (coercive_base_pos b o x) _)

omit [NeZero N] [NeZero b] in
private theorem condRadial_at_center (a s : ℝ) (x : TorusSite N) :
    condRadial b a s x x = (1 + b : ℝ) ^ s := by
  simp [condRadial, coercive_dist_self]

omit [NeZero N] [NeZero b] in
public theorem condRadial_exp (a : ℝ) (x z : TorusSite N) :
    condRadial b a 0 x z = Real.exp (a * torusDist z x / b) := by
  simp only [condRadial, Real.rpow_zero, mul_one]

public theorem cond_delta_norm (a : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) (x : TorusSite N) :
    condNormDual (fun z => (condRadial b a ζ x z)⁻¹ * (Pi.single x 1 : TorusField N) z)
      ≤ (b : ℝ) ^ (-ζ) := by
  classical
  have he : (∑ z, |(condRadial b a ζ x z)⁻¹ * (Pi.single x 1 : TorusField N) z| ^ (4 / 3 : ℝ)) =
      ((1 + b : ℝ) ^ ζ)⁻¹ ^ (4 / 3 : ℝ) := by
    refine (sum_eq_single x (fun z _ hz => ?_) (by simp)).trans ?_
    · simp [hz, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    · simp only [Pi.single_eq_same, mul_one, condRadial_at_center]
      rw [abs_of_pos (by positivity)]
  unfold condNormDual
  rw [he, ← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num,
    Real.rpow_one, Real.rpow_neg (Nat.cast_nonneg b)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos b) _)
    (Real.rpow_le_rpow (Nat.cast_nonneg b) (le_add_of_nonneg_left zero_le_one) hζ)

private theorem cond_block_base_sum (hb : Odd b) (x : TorusSite (b * n)) (y : TorusSite n) :
    ∑ z ∈ univ.filter (inBlock b y), (1 + b / (1 + torusDist z x)) ^ 2 ≤ 20000 * (b : ℝ) ^ 4 := by
  classical
  let S := univ.filter (inBlock b y)
  let d (z : TorusSite (b * n)) := torusDist1 x z
  let P (z : TorusSite (b * n)) := d z ≤ 2 * b
  let J (z : TorusSite (b * n)) := (1 + (d z : ℝ))⁻¹ ^ 2
  have hcard : S.card = b ^ 4 :=
    blockAvg_block_card (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave) b n hb y
  have hbp : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hpt (z : TorusSite (b * n)) :
      (1 + b / (1 + torusDist z x)) ^ 2 ≤ 4 + 8 * (b : ℝ) ^ 2 * (if P z then J z else 0) := by
    have hdist : (d z : ℝ) ≤ 2 * torusDist z x := by
      rw [coercive_dist_comm z x]
      exact torusDist1_le_two_dist x z
    have hnon := coercive_dist_nonneg z x
    have hden : 0 < 1 + torusDist z x := by positivity
    by_cases hz : P z
    · rw [ite_eq_left hz]
      have hratio : (b : ℝ) / (1 + torusDist z x) ≤ 2 * b * (1 + (d z : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ hden (by positivity)).2
        nlinarith only [mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg b),
          show (b : ℝ) ≥ 0 by positivity]
      have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (b : ℝ) / (1 + torusDist z x))
        (add_le_add_right hratio 1) 2
      exact ha.trans (by dsimp [J]; nlinarith only [sq_nonneg (2 * b * (1 + (d z : ℝ))⁻¹ - 1)])
    · rw [ite_eq_right hz, mul_zero, add_zero]
      have hd : (2 * b : ℝ) ≤ d z := by
        exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hz))
      have hratio : (b : ℝ) / (1 + torusDist z x) ≤ 1 :=
        (div_le_one hden).2 (by linarith only [hd, hdist])
      calc
        _ ≤ (1 + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (add_le_add_right hratio 1) 2
        _ = _ := by norm_num
  have hnear : (∑ z ∈ S, if P z then J z else 0) ≤ 256 * ((2 * b : ℝ) + 1) ^ 2 := by
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg
      (show S.filter P ⊆ univ.filter P from fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)
      (fun z _ _ => sq_nonneg _)).trans ?_
    simpa only [P, J, d, Nat.cast_mul, Nat.cast_ofNat] using torusDist1_ball_inv_sq_sum (2 * b) x
  calc
    _ ≤ ∑ z ∈ S, (4 + 8 * (b : ℝ) ^ 2 * (if P z then J z else 0)) := sum_le_sum fun z _ => hpt z
    _ ≤ 4 * (b : ℝ) ^ 4 + 8 * (b : ℝ) ^ 2 * (256 * ((2 * b : ℝ) + 1) ^ 2) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
      rw [mul_comm ((b : ℝ) ^ 4) 4]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hnear (show 0 ≤ 8 * (b : ℝ) ^ 2 by positivity)) _
    _ ≤ _ := by
      have hh := pow_le_pow_left₀ (show 0 ≤ 2 * (b : ℝ) + 1 by positivity)
        (show 2 * (b : ℝ) + 1 ≤ 3 * b by linarith only [hbp]) 2
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2048 * (b : ℝ) ^ 2 by positivity),
        show 0 ≤ (b : ℝ) ^ 4 by positivity]

/-- The dual norm of the weighted observation row keeps the exponential
decay to the block center, uniformly in the block width. -/
public theorem cond_block_norm (hb : Odd b) {c₀ ζ : ℝ} (hc : 0 ≤ c₀) (hζ : ζ ≤ 1)
    (x : TorusSite (b * n)) (y : TorusSite n) :
    condNormDual (fun z => condRadial b (-c₀) ζ x z * blockAvg b n y z) ≤
      (20000 : ℝ) ^ (3 / 4 : ℝ) * Real.exp c₀ * Real.exp (-c₀ * torusDist x (scaleSite b y) / b) := by
  classical
  let S := univ.filter (inBlock b y)
  let E := Real.exp c₀ * Real.exp (-c₀ * torusDist x (scaleSite b y) / b)
  let B (z : TorusSite (b * n)) := 1 + (b : ℝ) / (1 + torusDist z x)
  let L := E * ((b : ℝ) ^ 3)⁻¹
  have hbp : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hLp : 0 < L := by dsimp [L, E]; positivity
  have hB (z : TorusSite (b * n)) : 1 ≤ B z := coercive_base_ge_one b x z
  have hAbs (z : TorusSite (b * n)) :
      |condRadial b (-c₀) ζ x z * blockAvg b n y z| ^ (4 / 3 : ℝ) =
      if inBlock b y z then
        (Real.exp (-c₀ * torusDist z x / b) * B z ^ ζ * ((b : ℝ) ^ 3)⁻¹) ^ (4 / 3 : ℝ)
      else 0 := by
    rw [blockAvg, Matrix.of_apply]
    split_ifs with h
    · rw [abs_of_nonneg]
      · rfl
      · unfold condRadial
        exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (zero_le_one.trans (hB z)) _)) (by positivity)
    · rw [mul_zero, abs_zero, Real.zero_rpow (by norm_num)]
  have hcell (z : TorusSite (b * n)) (hz : z ∈ S) :
      (Real.exp (-c₀ * torusDist z x / b) * B z ^ ζ * ((b : ℝ) ^ 3)⁻¹) ^ (4 / 3 : ℝ) ≤
        L ^ (4 / 3 : ℝ) * B z ^ 2 := by
    have hdist := (coercive_dist_triangle x z (scaleSite b y)).trans
      (add_le_add_right (coercive_block_radius y z (mem_filter.mp hz).2) _)
    rw [coercive_dist_comm x z] at hdist
    have he : Real.exp (-c₀ * torusDist z x / b) ≤ E := by
      dsimp [E]
      rw [← Real.exp_add, Real.exp_le_exp]
      have hm := mul_le_mul_of_nonneg_left hdist hc
      field_simp
      linarith only [hm]
    have hq : (B z ^ ζ) ^ (4 / 3 : ℝ) ≤ B z ^ 2 := by
      rw [← Real.rpow_mul ((zero_le_one.trans (hB z))), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hB z) (by linarith only [hζ])
    have hBz : 0 ≤ B z := zero_le_one.trans (hB z)
    calc
      _ ≤ (L * B z ^ ζ) ^ (4 / 3 : ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        dsimp [L]
        rw [mul_right_comm E]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
      _ = L ^ (4 / 3 : ℝ) * (B z ^ ζ) ^ (4 / 3 : ℝ) := Real.mul_rpow hLp.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  have hsum : (∑ z, |condRadial b (-c₀) ζ x z * blockAvg b n y z| ^ (4 / 3 : ℝ)) ≤
      L ^ (4 / 3 : ℝ) * (20000 * (b : ℝ) ^ 4) := by
    simp_rw [hAbs, ← sum_filter]
    exact (sum_le_sum hcell).trans (by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cond_block_base_sum hb x y) (by positivity))
  unfold condNormDual
  refine (Real.rpow_le_rpow (by positivity) hsum (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hLp.le,
    show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hbp.le, show ((4 : ℕ) : ℝ) * (3 / 4) = (3 : ℝ) by norm_num]
  rw [show (b : ℝ) ^ (3 : ℝ) = (b : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ _]
  dsimp [L, E]
  field_simp

end Phi44.Proofs

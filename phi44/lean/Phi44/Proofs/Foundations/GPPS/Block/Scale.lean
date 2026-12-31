module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The spin scale and exchange of GPPS equation (3.4) -/

open Filter Phi44.GPPS
open scoped Topology

namespace Phi44.Proofs.GPPS.Block

public theorem spinScale_pos (g : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) :
    0 < spinScale g N := by
  unfold spinScale
  positivity

private theorem radius_eq (g : ℝ) (N : ℕ) (hN : 0 < N) :
    spinScale g N * N = (3 * g) ^ (-(1 / 4) : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
  rw [spinScale, mul_assoc]
  congr 1
  calc
    _ = (N : ℝ) ^ (-(3 / 4) : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hN)]; norm_num

public theorem tendsto_spinScale (g : ℝ) :
    Tendsto (spinScale g) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  change Tendsto (fun n => spinScale g n) atTop (𝓝 0)
  simpa only [spinScale, Function.comp_apply, mul_zero] using h.const_mul ((3 * g) ^ (-(1 / 4) : ℝ))

public theorem tendsto_radius (g : ℝ) (hg : 0 < g) :
    Tendsto (fun N => spinScale g N * N) atTop atTop := by
  have h := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : 0 < (3 * g) ^ (-(1 / 4) : ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (radius_eq g N hN).symm

public theorem radius_pow_four (g : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) :
    (spinScale g N * N) ^ 4 = (N : ℝ) / (3 * g) := by
  rw [radius_eq g N hN, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 3 * g),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  rw [show (-(1 / 4) : ℝ) * (4 : ℕ) = -1 by norm_num,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_neg_one, Real.rpow_one]
  rw [div_eq_mul_inv, mul_comm]

public theorem blockExchange_eq (g lam : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) :
    blockExchange g lam N = (N : ℝ)⁻¹ - (8 + lam) * spinScale g N ^ 2 := by
  have hg' : 0 < 3 * g := by positivity
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [blockExchange, spinScale, mul_pow, ← Real.rpow_mul_natCast hg'.le,
    ← Real.rpow_mul_natCast hn'.le, Real.sqrt_eq_rpow]
  have h₁ : (-(1 / 4) : ℝ) * (2 : ℕ) = -(1 / 2) := by norm_num
  have h₂ : (-(3 / 4) : ℝ) * (2 : ℕ) = -(1 / 2) + -1 := by norm_num
  rw [h₁, h₂, Real.rpow_add hn', Real.rpow_neg hg'.le, Real.rpow_neg hn'.le,
    Real.rpow_neg_one]
  ring

public theorem eventually_blockExchange_pos (g lam : ℝ) (hg : 0 < g) :
    ∀ᶠ N in atTop, 0 < blockExchange g lam N := by
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (by positivity : 0 < (3 * g) ^ (1 / 2 : ℝ))
  filter_upwards [h.eventually_gt_atTop (max 1 (8 + lam)), eventually_gt_atTop (0 : ℕ)]
    with N hd hN
  have hd' : 0 < (3 * g) ^ (1 / 2 : ℝ) * Real.sqrt N :=
    (zero_lt_one.trans_le (le_max_left _ _)).trans hd
  rw [blockExchange]
  exact div_pos (sub_pos.mpr ((div_lt_one hd').mpr ((le_max_right _ _).trans_lt hd)))
    (Nat.cast_pos.mpr hN)

public theorem tendsto_collision_scale (g : ℝ) :
    Tendsto (fun N => spinScale g N ^ 2 * N) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hh := h.const_mul (((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [spinScale, mul_pow, ← Real.rpow_mul_natCast hn.le, mul_assoc]
  congr 1
  change (N : ℝ) ^ (-(1 / 2) : ℝ) = _
  symm
  calc
    _ = (N : ℝ) ^ (-(3 / 4) * (2 : ℕ) : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

end Phi44.Proofs.GPPS.Block

module

public import SigmaModel.Proofs.Moves.PairTrace.Pair
public import SigmaModel.Proofs.Moves.PairTrace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power trace on a pair (P2:L1576–1582, L1618–1625)
The scalar power is twice differentiable along the flow, also at coincident spins.
-/

public section

namespace SigmaModel.PairTrace

open Compact
open scoped InnerProductSpace
noncomputable section

private theorem pair_hasDerivAt {n : ℕ} (a b : ℝ) (z u v : Sph n) (t : ℝ) :
    HasDerivAt (pairDeficit a b z u v) (deriv (pairDeficit a b z u v) t) t := by
  exact (pairDeficit_deriv a b z u v t).deriv ▸ pairDeficit_deriv a b z u v t

private theorem pair_hasSecond {n : ℕ} (a b : ℝ) (z u v : Sph n) :
    HasDerivAt (deriv (pairDeficit a b z u v))
      (deriv (deriv (pairDeficit a b z u v)) 0) 0 := by
  exact (pairDeficit_second a b z u v).deriv ▸ pairDeficit_second a b z u v

/-- First derivative of the deficit to the five-fourths power. -/
theorem pair_power_first {n : ℕ} (a b : ℝ) (z u v : Sph n) (t : ℝ) :
    let s := pairDeficit a b z u v
    HasDerivAt (fun t => s t ^ (5/4 : ℝ))
      (5/4 * s t ^ (1/4 : ℝ) * deriv s t) t := by
  intro s
  have h := (Real.hasDerivAt_rpow_const (x := s t) (p := (5/4 : ℝ))
    (Or.inr (by norm_num))).comp t (pair_hasDerivAt a b z u v t)
  convert h using 1
  · rfl
  · rw [show (5/4 : ℝ) - 1 = 1/4 by norm_num]

/-- Second derivative at zero of the deficit to the five-fourths power. -/
theorem pair_power_second {n : ℕ} (a b : ℝ) (z u v : Sph n) :
    let s := pairDeficit a b z u v
    HasDerivAt (deriv (fun t => s t ^ (5/4 : ℝ)))
      (if s 0 = 0 then 0 else
        5/4 * (s 0 ^ (1/4 : ℝ) * deriv (deriv s) 0 +
          1/4 * s 0 ^ (-3/4 : ℝ) * (deriv s 0)^2)) 0 := by
  intro s
  have hfirst : deriv (fun t => s t ^ (5/4 : ℝ)) =
      fun t => 5/4 * s t ^ (1/4 : ℝ) * deriv s t :=
    funext fun t => (pair_power_first a b z u v t).deriv
  have hs := pair_hasDerivAt a b z u v 0
  have hss := pair_hasSecond a b z u v
  rw [hfirst]
  by_cases hzero : s 0 = 0
  · rw [ite_eq_left hzero]
    have hmin : IsLocalMin s 0 := by
      apply Filter.Eventually.of_forall
      intro t
      rw [hzero]
      exact pairDeficit_nonneg a b z u v t
    have hz : deriv s 0 = 0 := hmin.deriv_eq_zero
    have hc : ContinuousAt (fun t => 5/4 * s t ^ (1/4 : ℝ)) 0 :=
      continuousAt_const.mul
        ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp hs.continuousAt)
    have h := hasDerivAt_mul_vanishing hc hss hz
    convert h using 1
    simp [hzero]
  · rw [ite_eq_right hzero]
    have hpow := (Real.hasDerivAt_rpow_const (p := (1/4 : ℝ)) (Or.inl hzero)).comp 0 hs
    convert (hpow.const_mul (5/4)).mul hss using 1
    · funext t
      change (5/4 : ℝ) * s t ^ (1/4 : ℝ) * deriv s t =
        (5/4 : ℝ) * s t ^ (1/4 : ℝ) * deriv s t
      rfl
    · rw [show (1/4 : ℝ) - 1 = -3/4 by norm_num]
      simp only [Function.comp_apply]
      dsimp only [s]
      ring

/-- Convert the power of a chord to a power of its deficit. -/
theorem chord_pow_deficit {n : ℕ} (u v : Amb n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u-v‖ ^ p = 2 ^ (5/4 : ℝ) * (1 - ⟪u,v⟫_ℝ) ^ (5/4 : ℝ) := by
  have h : ‖u-v‖ ^ 2 = 2 * (1 - ⟪u,v⟫_ℝ) := by
    rw [norm_sub_sq_real, hu, hv]
    ring
  have hs : 0 ≤ 1 - ⟪u,v⟫_ℝ := by nlinarith [sq_nonneg ‖u-v‖]
  rw [show p = (2 : ℝ) * (5/4 : ℝ) by norm_num [p],
    Real.rpow_mul (norm_nonneg _), Real.rpow_two, h, Real.mul_rpow (by norm_num) hs]

private theorem deficit_bounds {n : ℕ} (u v : Sph n) :
    0 ≤ 1 - ⟪(u : Amb n), (v : Amb n)⟫_ℝ ∧
      1 - ⟪(u : Amb n), (v : Amb n)⟫_ℝ ≤ 2 := by
  have h := abs_real_inner_le_norm (u : Amb n) (v : Amb n)
  simp only [show ‖(u : Amb n)‖ = 1 by simp, show ‖(v : Amb n)‖ = 1 by simp,
    mul_one, abs_le] at h
  constructor <;> linarith

/-- The trace of a single deficit power, before the constant converting it to chord power. -/
theorem pair_power_trace {n : ℕ} (hn : 4 ≤ n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v : Sph n) :
    let s := 1 - ⟪(u : Amb n), (v : Amb n)⟫_ℝ
    ∑ i : Fin n, deriv (deriv (fun t => pairDeficit a b (basisSpin i) u v t ^
      (5/4 : ℝ))) 0 ≤
      -(a*b) * s ^ (5/4 : ℝ) + (5/4*n) * (a-b)^2 * s ^ (1/4 : ℝ) := by
  intro s
  have hs : 0 ≤ s ∧ s ≤ 2 := deficit_bounds u v
  have hzero (i : Fin n) : pairDeficit a b (basisSpin i) u v 0 = s :=
    pairDeficit_zero a b _ u v
  by_cases h : s = 0
  · simp_rw [(pair_power_second a b _ u v).deriv, hzero, h]
    simp only [ite_true]
    simp [Real.zero_rpow (by norm_num : (5/4 : ℝ) ≠ 0)]
  have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
  simp_rw [(pair_power_second a b _ u v).deriv, hzero, ite_eq_right h,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  have htr := pair_second_sum a b u v
  have hsq := pair_deriv_sq_sum a b u v
  change (∑ i : Fin n, deriv (deriv (pairDeficit a b (basisSpin i) u v)) 0) =
    (n-1 : ℝ)*(1-s)*(a-b)^2 - 2*a*b*s*(n-3+s) at htr
  change (∑ i : Fin n, (deriv (pairDeficit a b (basisSpin i) u v) 0)^2) =
    s*(2-s)*((a-b)^2+2*a*b*s) at hsq
  rw [← Finset.mul_sum, htr, ← Finset.mul_sum, hsq]
  have hpow : s ^ (5/4 : ℝ) = s * s ^ (1/4 : ℝ) := by
    rw [show (5/4 : ℝ) = 1 + 1/4 by norm_num, Real.rpow_add hp, Real.rpow_one]
  have hpow' : s ^ (-3/4 : ℝ) * s = s ^ (1/4 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hp]
    norm_num
  rw [hpow]
  have he : (1/4 : ℝ) * s ^ (-3/4 : ℝ) *
      (s*(2-s)*((a-b)^2+2*a*b*s)) =
      1/4 * s ^ (1/4 : ℝ) * ((2-s)*((a-b)^2+2*a*b*s)) := by
    rw [← hpow']
    ring
  -- Collect the positive factor of the power derivative.
  rw [he]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcoef : (n-1 : ℝ)*(1-s)+(2-s)/4 ≤ n := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith) hs.1]
  have hneg : 1 ≤ (5/2 : ℝ)*((n : ℝ)-3+s-(2-s)/4) := by linarith
  have h1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (a-b))
  have h2 := mul_le_mul_of_nonneg_right hneg (mul_nonneg (mul_nonneg ha hb) hs.1)
  have h3 : (5/4 : ℝ)*((n-1)*(1-s)*(a-b)^2 - 2*a*b*s*(n-3+s) +
      (2-s)*((a-b)^2+2*a*b*s)/4) ≤ -(a*b)*s + (5/4*n)*(a-b)^2 := by
    linarith only [h1, h2]
  have hh := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hs.1 (1/4 : ℝ))
  linarith only [hh]

end
end SigmaModel.PairTrace


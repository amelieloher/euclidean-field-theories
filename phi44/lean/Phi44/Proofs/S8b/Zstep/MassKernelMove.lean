module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Analysis.Calculus.MeanValue

/-! # Changing the stiffness in the projected mass kernel (paper lines 2094 and 2245) -/

open Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

/-- Differentiate the product of the two conditional-mean kernels before
summing over the fine torus. This keeps the estimate uniform in the level. -/
public theorem zstep_massKernel_move (h : GaussianReference.Stmt) :
    ∃ c > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ m : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y : TorusSite N,
        |refInvDerivT b m N ν' t x y - refInvDerivT b m N ν t x y| ≤
          L * |ν' - ν| * exp (-c * torusDist x y) := by
  obtain ⟨c, hc, C, hC, hRef⟩ := h
  let a := c / 2
  let W := (2 * (1 + (a / 2)⁻¹)) ^ 4
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a / 2, by positivity, 2 * C ^ 2 * W, by dsimp [W]; positivity, ?_⟩
  intro b N _ _ hb ho he m t ht ν hv ν' hv' x y
  let s := (b : ℝ) ^ m
  have hs : 1 ≤ s := one_le_pow₀ (by exact_mod_cast NeZero.pos b)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let J (v : ℝ) := condMean b 0 m N v t
  let d (z : TorusSite (b ^ m * N)) (w : TorusSite N) :=
    (torusDist1 z (scaleSite (b ^ m) w) : ℝ)
  let e (z : TorusSite (b ^ m * N)) (w : TorusSite N) := exp (-a * d z w / s)
  have get v (hh : v ∈ Set.Icc (1 / 2 : ℝ) 2) := (hRef b hb ho).1 N he m v hh t ht
  have hJ (v : ℝ) (hh : v ∈ Set.Icc (1 / 2 : ℝ) 2) z w :
      |J v z w| + |deriv (fun u => J u z w) v| ≤ C * s⁻¹ * e z w := by
    have q := (get v hh).2.2.2.2.2.2.1 0 (Nat.zero_le m) z w
    simp only [Nat.sub_zero] at q
    refine (le_add_of_nonneg_right (by positivity)).trans (q.trans ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    apply div_le_div_of_nonneg_right _ hs₀.le
    have hdist := levels_dist1_le_two_dist z (scaleSite (b ^ m) w)
    dsimp [d, a]
    nlinarith only [mul_le_mul_of_nonneg_left hdist hc.le]
  have hprod z (v : ℝ) (hh : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
      HasDerivAt (fun u => J u z x * J u z y)
        (deriv (fun u => J u z x) v * J v z y + J v z x * deriv (fun u => J u z y) v) v := by
    have hdiff w : DifferentiableAt ℝ (fun u => J u z w) v := by
      simpa only [J, Nat.sub_zero] using (get v hh).2.2.1 0 (Nat.zero_le m) z w
    exact (hdiff x).hasDerivAt.mul (hdiff y).hasDerivAt
  have hpoint z :
      |J ν' z x * J ν' z y - J ν z x * J ν z y| ≤
        (2 * (C * s⁻¹) ^ 2 * (e z x * e z y)) * |ν' - ν| := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun v => deriv (fun u => J u z x) v * J v z y +
        J v z x * deriv (fun u => J u z y) v)
      (fun v hv => (hprod z v hv).hasDerivWithinAt) _ (convex_Icc _ _) hv hv'
    intro v hh
    rw [Real.norm_eq_abs]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    have hx := hJ v hh z x
    have hy := hJ v hh z y
    have h₁ := mul_le_mul (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hx)
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hy) (abs_nonneg _) (by positivity : 0 ≤ C * s⁻¹ * e z x)
    have h₂ := mul_le_mul (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hx)
      (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hy) (abs_nonneg _) (by positivity : 0 ≤ C * s⁻¹ * e z x)
    nlinarith only [h₁, h₂]
  have hdecay (z : TorusSite (b ^ m * N)) :
      e z x * e z y ≤ exp (-(a / 2) * torusDist x y) * exp (-(a / 2) * d z x / s) := by
    have htri : s * torusDist x y ≤ d z x + d z y := by
      refine (mul_le_mul_of_nonneg_left (levels_dist_le_dist1 x y) hs₀.le).trans ?_
      dsimp only [s, d]
      exact_mod_cast (show b ^ m * torusDist1 x y ≤
          torusDist1 z (scaleSite (b ^ m) x) + torusDist1 z (scaleSite (b ^ m) y) by
        rw [← levels_dist1_scale, levels_dist1_symm z (scaleSite (b ^ m) x)]
        exact levels_dist1_triangle _ _ _)
    have hy : 0 ≤ d z y := Nat.cast_nonneg _
    dsimp only [e]
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    rw [← add_div, div_le_iff₀ hs₀, add_mul, div_mul_cancel₀ _ hs₀.ne']
    nlinarith only [mul_le_mul_of_nonneg_left htri ha.le, mul_nonneg ha.le hy]
  have hT (v : ℝ) (hh : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
      refInvDerivT b m N v t x y = (s ^ 2)⁻¹ * ∑ z, J v z x * J v z y :=
    ((get v hh).2.2.2.2.2.2.2.2.2.1 x y).deriv
  have hmesh : ∑ z : TorusSite (b ^ m * N), exp (-(a / 2) * d z x / s) ≤ W * s ^ 4 := by
    simpa only [d, levels_dist1_symm _ (scaleSite (b ^ m) x)] using
      levels_sum_exp_dist1_mesh (a / 2) s (by positivity) hs (scaleSite (b ^ m) x)
  rw [hT ν hv, hT ν' hv', ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← sum_sub_distrib]
  let K := 2 * (C * s⁻¹) ^ 2 * |ν' - ν| * exp (-(a / 2) * torusDist x y)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ (s ^ 2)⁻¹ * ∑ z, |J ν' z x * J ν' z y - J ν z x * J ν z y| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (s ^ 2)⁻¹ * ∑ z, K * exp (-(a / 2) * d z x / s) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun z _ => (hpoint z).trans ?_
      have hh := mul_le_mul_of_nonneg_left (hdecay z)
        (show 0 ≤ 2 * (C * s⁻¹) ^ 2 * |ν' - ν| by positivity)
      dsimp only [K]
      nlinarith only [hh]
    _ ≤ (s ^ 2)⁻¹ * (K * (W * s ^ 4)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmesh hK) (by positivity)
    _ = _ := by dsimp [K]; field_simp [hs₀.ne']

end Phi44.Proofs

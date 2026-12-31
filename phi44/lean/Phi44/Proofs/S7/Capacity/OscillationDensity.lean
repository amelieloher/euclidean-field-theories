module

public import Phi44.Proofs.S7.Capacity.EnvelopeCost
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pointwise density of the weighted oscillation

Paper lines 1133–1142. Separate the oscillation into pairs where the
affine approximation applies and the exponentially small tail.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- Site density of the nonlocal oscillation form. -/
@[expose] public noncomputable def capacityOscillationDensity {N : ℕ} [NeZero N]
    (r : ℝ) (f : TorusField N) (x : TorusSite N) : ℝ :=
  ∑ y, Real.exp (-r * torusDist x y) * (f y - f x) ^ 2

public theorem capacity_density_nonneg {N : ℕ} [NeZero N]
    (r : ℝ) (f : TorusField N) (x : TorusSite N) : 0 ≤ capacityOscillationDensity r f x :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- A global bound on two-point oscillations bounds the density, uniformly
in the torus size. -/
public theorem capacity_density_of_pair {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (f : TorusField N) (x : TorusSite N) (g : ℝ),
      (∀ y, |f y - f x| ≤ torusDist x y * Real.exp ((r / 8) * torusDist x y) * g) →
      capacityOscillationDensity r f x ≤ B * g ^ 2 := by
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass (by positivity : 0 < 3 * r / 8)
  let C := 8 / (3 * r / 4) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * K, by positivity, ?_⟩
  intro N _ f x g hpair
  have hterm (y : TorusSite N) : Real.exp (-r * torusDist x y) * (f y - f x) ^ 2 ≤
      C * g ^ 2 * Real.exp (-(3 * r / 8) * torusDist x y) := by
    let d := torusDist x y
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hpair y) 2
    rw [sq_abs, mul_pow, mul_pow, ← Real.exp_nat_mul] at hh
    calc
      _ ≤ Real.exp (-r * d) * (d ^ 2 * Real.exp (2 * (r / 8 * d)) * g ^ 2) :=
        mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
      _ = g ^ 2 * (d ^ 2 * Real.exp (-(3 * r / 4) * d)) := by
        have he : Real.exp (-r * d) * Real.exp (2 * (r / 8 * d)) =
            Real.exp (-(3 * r / 4) * d) := by rw [← Real.exp_add]; congr 1; ring
        rw [← he]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (capacity_exp_absorb_sq (by positivity : 0 < 3 * r / 4)
        (coercive_dist_nonneg x y)) (sq_nonneg _)).trans_eq (by
          rw [show -(3 * r / 4 / 2) = -(3 * r / 8) by ring]
          ring)
  refine (sum_le_sum fun y _ => hterm y).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hm N x) (mul_nonneg hC.le (sq_nonneg _))).trans_eq (by ring)

/-- A bound on near pairs by an affine slope and an error, together with a
global difference bound, controls the oscillation density. -/
public theorem capacity_density_of_affine {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (f : TorusField N) (x : TorusSite N)
      (g E S R : ℝ), 0 ≤ S →
      (∀ y, |f y - f x| ≤ torusDist x y * Real.exp ((r / 8) * torusDist x y) * g) →
      (∀ y, torusDist x y ≤ R → |f y - f x| ≤ 2 * Real.sqrt S * torusDist x y + 2 * E) →
      capacityOscillationDensity r f x ≤ B * S + B * E ^ 2 + B * Real.exp (-(r / 4) * R) * g ^ 2 := by
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass (by positivity : 0 < r / 4)
  let C := 8 / (r / 2) ^ 2
  let L := 8 * C + 8 + C
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨K * L, by positivity, ?_⟩
  intro N _ f x g E S R hS hpair hnear
  have hterm (y : TorusSite N) : Real.exp (-r * torusDist x y) * (f y - f x) ^ 2 ≤
      (L * S + L * E ^ 2 + L * Real.exp (-(r / 4) * R) * g ^ 2) *
        Real.exp (-(r / 4) * torusDist x y) := by
    let d := torusDist x y
    have hd : 0 ≤ d := coercive_dist_nonneg _ _
    have he₁ : Real.exp (-r * d) ≤ Real.exp (-(r / 4) * d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hr]) hd)
    have he₂ : Real.exp (-(r / 2 / 2) * d) = Real.exp (-(r / 4) * d) := by
      congr 1
      ring
    have hpoly := capacity_exp_absorb_sq (half_pos hr) hd
    rw [he₂] at hpoly
    change d ^ 2 * Real.exp (-(r / 2) * d) ≤ C * Real.exp (-(r / 4) * d) at hpoly
    have hLC : C ≤ L := by dsimp only [L]; linarith only [hC]
    have hLC' : 8 * C ≤ L := by dsimp only [L]; linarith only [hC]
    have hL8 : 8 ≤ L := by dsimp only [L]; linarith only [hC]
    by_cases h : d ≤ R
    · have hsq := pow_le_pow_left₀ (abs_nonneg _) (hnear y h) 2
      rw [sq_abs] at hsq
      have hh : (2 * Real.sqrt S * d + 2 * E) ^ 2 ≤ 8 * S * d ^ 2 + 8 * E ^ 2 := by
        have hse := Real.sq_sqrt hS
        nlinarith only [sq_nonneg (Real.sqrt S * d - E),
          congrArg (fun t : ℝ => t * d ^ 2) hse]
      have hp : d ^ 2 * Real.exp (-r * d) ≤ C * Real.exp (-(r / 4) * d) :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith only [hr]) hd)) (sq_nonneg d)).trans hpoly
      calc
        _ ≤ Real.exp (-r * d) * (8 * S * d ^ 2 + 8 * E ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq.trans hh) (Real.exp_pos _).le
        _ = 8 * S * (d ^ 2 * Real.exp (-r * d)) + 8 * E ^ 2 * Real.exp (-r * d) := by ring
        _ ≤ 8 * S * (C * Real.exp (-(r / 4) * d)) + 8 * E ^ 2 * Real.exp (-(r / 4) * d) :=
          add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
            (mul_le_mul_of_nonneg_left he₁ (by positivity))
        _ ≤ _ := by
          have h₁ := mul_le_mul_of_nonneg_right hLC' hS
          have h₂ := mul_le_mul_of_nonneg_right hL8 (sq_nonneg E)
          have h₃ : 0 ≤ L * Real.exp (-(r / 4) * R) * g ^ 2 := by positivity
          have hh' : 8 * C * S + 8 * E ^ 2 ≤ L * S + L * E ^ 2 + L * Real.exp (-(r / 4) * R) * g ^ 2 := by
            linarith only [h₁, h₂, h₃]
          exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le)
    · have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpair y) 2
      rw [sq_abs, mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
      have hf : Real.exp (-(r / 4) * d) ≤ Real.exp (-(r / 4) * R) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge h) (by linarith only [hr]))
      calc
        _ ≤ Real.exp (-r * d) * (d ^ 2 * Real.exp (2 * (r / 8 * d)) * g ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = (d ^ 2 * Real.exp (-(r / 2) * d)) * Real.exp (-(r / 4) * d) * g ^ 2 := by
          have hh : Real.exp (-r * d) * Real.exp (2 * (r / 8 * d)) =
              Real.exp (-(r / 2) * d) * Real.exp (-(r / 4) * d) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination d ^ 2 * g ^ 2 * hh
        _ ≤ (C * Real.exp (-(r / 4) * d)) * Real.exp (-(r / 4) * R) * g ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hpoly hf (Real.exp_pos _).le (by positivity)) (sq_nonneg _)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right hLC (show 0 ≤ Real.exp (-(r / 4) * R) * g ^ 2 by positivity)
          have hp : C * Real.exp (-(r / 4) * R) * g ^ 2 ≤
              L * S + L * E ^ 2 + L * Real.exp (-(r / 4) * R) * g ^ 2 := by
            linarith only [hh, show 0 ≤ L * S by positivity, show 0 ≤ L * E ^ 2 by positivity]
          exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  refine (sum_le_sum fun y _ => hterm y).trans ?_
  rw [← mul_sum]
  have hh : 0 ≤ L * S + L * E ^ 2 + L * Real.exp (-(r / 4) * R) * g ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_left (hm N x) hh).trans_eq (by ring)

end Phi44.Proofs

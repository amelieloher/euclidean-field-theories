module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.Expand.Profile
import Phi44.Proofs.S8a.Expand.Jets
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The Hessian bound for the Wick quartic in lines 1848–1852. -/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs.Expand

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}

private theorem levelZeroCov_abs (D : ℝ)
    (hC : ∀ y z, |refCov b m N ν t y z| ≤ D)
    (x : TorusSite (b ^ (m - 0) * N)) :
    |levelZeroCov b m N ν t x x| ≤
      D * (∑ y, |condMean b 0 m N ν t x y|) ^ 2 := by
  let J := condMean b 0 m N ν t
  let S := refCov b m N ν t
  change |(J * S * Jᵀ) x x| ≤ _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, ∑ y, D * (|J x y| * |J x z|) := by
      refine sum_le_sum fun z _ => ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul, mul_left_comm D]
      rw [← mul_assoc |J x y| D |J x z|]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC y z) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by
      change _ = D * (∑ y, |J x y|) ^ 2
      simp only [← mul_sum, ← sum_mul, pow_two]

private theorem row_square {X : Type*} (J : Matrix X (TorusSite N) ℝ) (x : X) (φ : TorusField N) :
    (J *ᵥ φ) x ^ 2 ≤ 2 * (∑ y, |J x y|) * (∑ y, |J x y| * Real.exp |φ y|) := by
  let l (y : TorusSite N) := Real.sqrt |J x y|
  have hl (y : TorusSite N) : l y ^ 2 = |J x y| := Real.sq_sqrt (abs_nonneg _)
  have hc := sum_mul_sq_le_sq_mul_sq univ l (fun y => l y * |φ y|)
  have hh (y : TorusSite N) : l y * (l y * |φ y|) = |J x y| * |φ y| := by
    rw [← mul_assoc, ← pow_two, hl]
  simp only [hh, mul_pow, hl] at hc
  have he (y : TorusSite N) : |φ y| ^ 2 ≤ 2 * Real.exp |φ y| := by
    have := Real.pow_div_factorial_le_exp |φ y| (abs_nonneg _) 2
    norm_num at this
    rw [sq_abs]
    linarith only [this]
  calc
    _ = |(J *ᵥ φ) x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ y, |J x y| * |φ y|) ^ 2 := by
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      rw [Matrix.mulVec, dotProduct]
      simpa only [abs_mul] using (abs_sum_le_sum_abs (fun y => J x y * φ y) univ)
    _ ≤ (∑ y, |J x y|) * ∑ y, |J x y| * |φ y| ^ 2 := hc
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ) (∑ y, |J x y|), mul_assoc, mul_sum (a := (2 : ℝ))]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
        by rw [mul_left_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left (he y) (abs_nonneg _))
        (sum_nonneg fun _ _ => abs_nonneg _)

/-- The localized Hessian estimate following from the reference profile and covariance bounds. -/
public theorem quartic_hessian_bound (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t g r : ℝ),
      ν ∈ Set.Icc (1 / 2 : ℝ) 2 → 0 ≤ g → 0 < r → r ≤ c / 4 →
      (∀ y z, |refCov b m N ν t y z| ≤ D) →
      (∀ (x : TorusSite (b ^ (m - 0) * N)) (y : TorusSite N),
        |condMean b 0 m N ν t x y| ≤ D * ((b : ℝ) ^ (m - 0))⁻¹ *
          Real.exp (-c * torusDist x (scaleSite (b ^ (m - 0)) y) / (b : ℝ) ^ (m - 0))) →
      ∀ (φ : TorusField N) (xs : Fin 2 → TorusSite N),
        |derivEntry 2 (quarticPart b m N ν t g) φ xs| ≤ B * g * envGrowth r 1 xs φ := by
  let R := D * convexExpMass (c / 2)
  let T := D ^ 3 * fineMass (c / 2)
  have hR : 0 < R := mul_pos hD (convexExpMass_pos (by positivity))
  have hT : 0 < T := by unfold T fineMass; positivity
  refine ⟨12 * ((2 + D) * R) * T, by positivity, ?_⟩
  intro b _ m N _ ν t g r hν hg _hr hrc hC hJ φ xs
  let s := b ^ (m - 0)
  let J := condMean b 0 m N ν t
  let E (y : TorusSite N) := Real.exp |φ y|
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hs : (0 : ℝ) < s := by simp only [s, Nat.cast_pow]; positivity
  have hscaled (x : TorusSite (s * N)) (y : TorusSite N) :
      |J x y| ≤ D * (s : ℝ)⁻¹ * Real.exp (-c * torusDist x (scaleSite s y) / (s : ℝ)) := by
    simpa only [s, J, Nat.cast_pow] using hJ x y
  obtain ⟨hrow, htriple⟩ := profile_sums hc hD.le J hscaled
  have hweight (x : TorusSite (s * N)) :
      |(J *ᵥ φ) x ^ 2 - levelZeroCov b m N ν t x x| ≤
        (2 + D) * R * (s : ℝ)⁻¹ * ∑ y, |J x y| * E y := by
    have hn (y : TorusSite N) : 1 ≤ E y := Real.one_le_exp (abs_nonneg _)
    have hsum : ∑ y, |J x y| ≤ ∑ y, |J x y| * E y := sum_le_sum fun y _ =>
      le_mul_of_one_le_right (abs_nonneg _) (hn y)
    have h1 := mul_le_mul_of_nonneg_right (hrow x)
      (show 0 ≤ ∑ y, |J x y| * E y from sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    have h2 := levelZeroCov_abs D hC x
    have h3 := mul_le_mul (hrow x) hsum (sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg hR.le (inv_nonneg.mpr hs.le))
    calc
      _ ≤ |(J *ᵥ φ) x ^ 2| + |levelZeroCov b m N ν t x x| := abs_sub ..
      _ = (J *ᵥ φ) x ^ 2 + |levelZeroCov b m N ν t x x| := by
        rw [abs_of_nonneg (sq_nonneg ((J *ᵥ φ) x))]
      _ ≤ 2 * (∑ y, |J x y|) * (∑ y, |J x y| * E y) +
          D * (∑ y, |J x y|) ^ 2 := add_le_add (row_square J x φ) h2
      _ ≤ _ := by
        change _ ≤ (2 + D) * (D * convexExpMass (c / 2)) * (s : ℝ)⁻¹ * ∑ y, |J x y| * E y
        have h4 := mul_le_mul_of_nonneg_left h3 hD.le
        nlinarith only [h1, h4]
  have hpoint (u : TorusSite N) :
      Real.exp (-(c / 4) * (torusDist u (xs 0) + torusDist u (xs 1))) ≤
        Real.exp (-r * ∑ i, torusDist u (xs i)) := by
    rw [Fin.sum_univ_two]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrc)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have henv :
      (∑ u, Real.exp (-r * ∑ i, torusDist u (xs i)) * E u) ≤ envGrowth r 1 xs φ := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hself : torusDist u u = 0 := by simp [torusDist, cdist]
    simpa only [hself, mul_zero, zero_add, E] using
      (single_le_sum (f := fun z => Real.exp (-r * torusDist u z + |φ z|))
        (fun _ _ => Real.exp_nonneg _) (mem_univ u))
  have hsumbound :
      (∑ x : TorusSite (s * N), (|J x (xs 0)| * |J x (xs 1)|) *
        |(J *ᵥ φ) x ^ 2 - levelZeroCov b m N ν t x x|) ≤
          ((2 + D) * R) * T * envGrowth r 1 xs φ := by
    calc
      _ ≤ ∑ x, (|J x (xs 0)| * |J x (xs 1)|) *
            ((2 + D) * R * (s : ℝ)⁻¹ * ∑ u, |J x u| * E u) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hweight x) (by positivity)
      _ = ((2 + D) * R) * ∑ u, (∑ x, (s : ℝ)⁻¹ * (|J x u| * |J x (xs 0)| * |J x (xs 1)|)) * E u := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
      _ ≤ ((2 + D) * R) * ∑ u, (T * Real.exp (-r * ∑ i, torusDist u (xs i))) * E u := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
          (by positivity)
        exact (htriple u (xs 0) (xs 1)).trans (mul_le_mul_of_nonneg_left (hpoint u) hT.le)
      _ ≤ _ := by
        rw [show (∑ u, (T * Real.exp (-r * ∑ i, torusDist u (xs i))) * E u) =
            T * ∑ u, Real.exp (-r * ∑ i, torusDist u (xs i)) * E u by simp only [mul_sum, mul_assoc]]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left henv (by positivity)
  have hgν : 3 * ν ^ 2 * g ≤ 12 * g := by
    have hx : ν ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hν.1]) hν.2 _
    nlinarith only [mul_le_mul_of_nonneg_right hx hg]
  rw [quartic_entry_two, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * ν ^ 2 * g)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  simp only [abs_mul]
  change (3 * ν ^ 2 * g) * _ ≤ _
  refine (mul_le_mul hgν hsumbound (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  ring

end Phi44.Proofs.Expand

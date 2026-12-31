module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Defs.S7.ReferenceLaw
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Analysis.Calculus.MeanValue

/-! # Changes of the reference kernels in Step 6 of Theorem 8.10 -/

open Finset Matrix Real

namespace Phi44.Proofs

private theorem stepC_lipschitz {f : ℝ → ℝ} {D ν ν' : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hf : ∀ a ∈ Set.Icc (1 / 2 : ℝ) 2, DifferentiableAt ℝ f a)
    (hD : ∀ a ∈ Set.Icc (1 / 2 : ℝ) 2, |deriv f a| ≤ D) :
    |f ν' - f ν| ≤ D * |ν' - ν| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a ha => (hf a ha).hasDerivAt.hasDerivWithinAt)
      (fun a ha => (Real.norm_eq_abs _).trans_le (hD a ha))
      (convex_Icc (1 / 2 : ℝ) 2) hν hν'

/-- The two reference kernels in the mass projection are locally Lipschitz
in stiffness, with a bound uniform in level and torus (paper line 2094). -/
public theorem stepC_reference_move (h : GaussianReference.Stmt) :
    ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y : TorusSite N,
        |(refCov b m N ν' t)⁻¹ x y - (refCov b m N ν t)⁻¹ x y| ≤
          D * |ν' - ν| * exp (-c * torusDist x y) ∧
        |refInvDerivT b m N ν' t x y - refInvDerivT b m N ν t x y| ≤
          D * |ν' - ν| * exp (-c * torusDist x y) := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  let a := c / 2
  let W := (2 * (1 + (a / 2)⁻¹)) ^ 4
  let D := C + 2 * C ^ 2 * W
  have ha : 0 < a := by dsimp [a]; positivity
  have hCD : C ≤ D := le_add_of_nonneg_right (by dsimp [W]; positivity)
  refine ⟨a / 2, by positivity, D, hC.trans_le hCD, ?_⟩
  intro b _ hb ho N _ he m t ht ν hν ν' hν' x y
  have href p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) := (h b hb ho).1 N he m p hp t ht
  constructor
  · have hM := stepC_lipschitz hν hν'
        (fun p hp => (href p hp).2.1 x y)
        (fun p hp => show |deriv (fun u => (refCov b m N u t)⁻¹ x y) p| ≤
            C * exp (-c * torusDist x y) from
          (by
            have hd := (href p hp).2.2.2.2.2.1 x y
            linarith only [hd, abs_nonneg ((refCov b m N p t)⁻¹ x y),
              abs_nonneg (deriv (fun u => (refCov b m N p u)⁻¹ x y) t)]))
    rw [mul_right_comm] at hM
    refine hM.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCD (abs_nonneg _)) ?_
      (exp_nonneg _) (by positivity))
    apply exp_le_exp.mpr
    dsimp [a]
    nlinarith only [mul_nonneg hc.le (show 0 ≤ torusDist x y from Real.sqrt_nonneg _)]
  · let s := (b : ℝ) ^ m
    have hs : 1 ≤ s := one_le_pow₀ (by exact_mod_cast NeZero.pos b)
    have hsp : 0 < s := zero_lt_one.trans_le hs
    let J (p : ℝ) := condMean b 0 m N p t
    let d (z : TorusSite (b ^ m * N)) (w : TorusSite N) :=
      (torusDist1 z (scaleSite (b ^ m) w) : ℝ)
    let L (z : TorusSite (b ^ m * N)) (w : TorusSite N) := C / s * exp (-a * d z w / s)
    have hL p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) z w :
        |J p z w| + |deriv (fun u => J u z w) p| ≤ L z w := by
      have hh := (href p hp).2.2.2.2.2.2.1 0 (Nat.zero_le m) z w
      simp only [Nat.sub_zero] at hh
      refine (le_add_of_nonneg_right (by positivity)).trans (hh.trans ?_)
      unfold L
      rw [div_eq_mul_inv C s]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
      apply div_le_div_of_nonneg_right _ hsp.le
      have ht := levels_dist1_le_two_dist z (scaleSite (b ^ m) w)
      dsimp [a, d]
      nlinarith only [mul_le_mul_of_nonneg_left ht hc.le]
    have hdiff z w : |J ν' z w - J ν z w| ≤ L z w * |ν' - ν| :=
      stepC_lipschitz hν hν' (fun p hp => (href p hp).2.2.1 0 (Nat.zero_le _) z w)
        (fun p hp => (le_add_of_nonneg_left (abs_nonneg _)).trans (hL p hp z w))
    have hT p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) :
        refInvDerivT b m N p t x y = (s ^ 2)⁻¹ * ∑ z, J p z x * J p z y := by
      exact ((href p hp).2.2.2.2.2.2.2.2.2.1 x y).deriv
    rw [hT ν hν, hT ν' hν', ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← sum_sub_distrib]
    have hterm (z : TorusSite (b ^ m * N)) :
        |J ν' z x * J ν' z y - J ν z x * J ν z y| ≤
          (2 * (C / s) ^ 2 * |ν' - ν| * exp (-(a / 2) * torusDist x y)) *
            exp (-(a / 2) * d z x / s) := by
      have htri : s * torusDist x y ≤ d z x + d z y := by
        refine (mul_le_mul_of_nonneg_left (levels_dist_le_dist1 x y) hsp.le).trans ?_
        dsimp only [s, d]
        exact_mod_cast (show b ^ m * torusDist1 x y ≤
            torusDist1 z (scaleSite (b ^ m) x) + torusDist1 z (scaleSite (b ^ m) y) by
          rw [← levels_dist1_scale, levels_dist1_symm z (scaleSite (b ^ m) x)]
          exact levels_dist1_triangle _ _ _)
      have hd : 0 ≤ d z y := Nat.cast_nonneg _
      have hprod : exp (-a * d z x / s) * exp (-a * d z y / s) ≤
          exp (-(a / 2) * torusDist x y) * exp (-(a / 2) * d z x / s) := by
        rw [← exp_add, ← exp_add]
        apply exp_le_exp.mpr
        rw [← add_div]
        apply (div_le_iff₀ hsp).mpr
        rw [add_mul, div_mul_cancel₀ _ hsp.ne']
        nlinarith only [mul_le_mul_of_nonneg_left htri ha.le, mul_nonneg ha.le hd]
      have hpoint p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) w : |J p z w| ≤ L z w :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans (hL p hp z w)
      rw [show J ν' z x * J ν' z y - J ν z x * J ν z y =
        (J ν' z x - J ν z x) * J ν' z y + J ν z x * (J ν' z y - J ν z y) by ring]
      refine (abs_add_le ..).trans ?_
      simp only [abs_mul]
      refine (add_le_add (mul_le_mul (hdiff z x) (hpoint _ hν' y) (abs_nonneg _) (by positivity))
        (mul_le_mul (hpoint _ hν x) (hdiff z y) (abs_nonneg _) (by positivity))).trans ?_
      dsimp [L]
      calc
        _ = 2 * (C / s) ^ 2 * |ν' - ν| * (exp (-a * d z x / s) * exp (-a * d z y / s)) := by ring
        _ ≤ _ := by
          rw [mul_assoc (2 * (C / s) ^ 2 * |ν' - ν|)]
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hsum : ∑ z : TorusSite (b ^ m * N), exp (-(a / 2) * d z x / s) ≤ W * s ^ 4 := by
      simpa only [d, levels_dist1_symm _ (scaleSite (b ^ m) x)] using
        levels_sum_exp_dist1_mesh (a / 2) s (by positivity) hs (scaleSite (b ^ m) x)
    refine mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity) |>.trans ?_
    have hA := sum_le_sum (fun z (_ : z ∈ (univ : Finset (TorusSite (b ^ m * N)))) => hterm z)
    rw [← mul_sum] at hA
    refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)).trans ?_
    calc
      _ = (2 * C ^ 2 * W) * |ν' - ν| * exp (-(a / 2) * torusDist x y) := by
        field_simp [hsp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (abs_nonneg _)) (exp_nonneg _)

end Phi44.Proofs

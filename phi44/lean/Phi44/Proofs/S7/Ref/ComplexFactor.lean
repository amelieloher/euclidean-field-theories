module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.Ring.GeomSum

/-!
# The entire centered block factor

The sine quotient of paper line 596 is represented by its finite centered
exponential sum. This removes its apparent poles for the strip argument in
line 665.
-/

open Finset Complex

namespace Phi44.Proofs

/-- Entire extension of one factor of the alias weight, for an odd block width. -/
@[expose] public noncomputable def complexAliasFactor (s : ℕ) (z : ℂ) : ℂ :=
  (s : ℂ)⁻¹ * ∑ u ∈ range s,
    exp (((u : ℂ) - (((s : ℤ) - 1) / 2 : ℤ)) * z * I)

/-- The finite exponential sum has no singularities. -/
public theorem complexAliasFactor_analytic (s : ℕ) (z : ℂ) :
    AnalyticAt ℂ (complexAliasFactor s) z := by
  unfold complexAliasFactor
  apply analyticAt_const.mul
  have h := Finset.analyticAt_sum (f := fun (i : ℕ) w => exp
    (((i : ℂ) - (((s : ℤ) - 1) / 2 : ℤ)) * w * I)) (c := z) (range s)
    (fun i _ => by fun_prop)
  convert h using 1
  funext w
  simp only [Finset.sum_apply]

private theorem centeredFactor_exp_sub (s : ℕ) [NeZero s] (hs : Odd s) (z : ℂ) :
    (exp (z / 2 * I) - exp (-(z / 2) * I)) * ((s : ℂ) * complexAliasFactor s z) =
      exp ((s : ℂ) * z / 2 * I) - exp (-((s : ℂ) * z / 2) * I) := by
  let r : ℤ := ((s : ℤ) - 1) / 2
  have hr : (s : ℂ) = 2 * (r : ℂ) + 1 := by
    have hr' : (s : ℤ) = 2 * r + 1 := by
      obtain ⟨k, hk⟩ := hs
      dsimp [r]
      omega
    exact_mod_cast hr'
  have hexp (u : ℕ) : exp (((u : ℂ) - (r : ℂ)) * z * I) =
      exp (-(r : ℂ) * z * I) * exp (z * I) ^ u := by
    rw [← Complex.exp_nat_mul, ← exp_add]
    congr 1
    ring
  have hdiff : exp (z / 2 * I) - exp (-(z / 2) * I) =
      exp (-(z / 2) * I) * (exp (z * I) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]
    congr 2
    ring
  have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  unfold complexAliasFactor
  rw [← mul_assoc (s : ℂ), mul_inv_cancel₀ hs', one_mul]
  change _ * (∑ u ∈ range s, exp (((u : ℂ) - (r : ℂ)) * z * I)) = _
  simp_rw [hexp]
  rw [← mul_sum, hdiff]
  calc
    _ = (exp (-(z / 2) * I) * exp (-(r : ℂ) * z * I)) *
        ((exp (z * I) - 1) * ∑ u ∈ range s, exp (z * I) ^ u) := by ring
    _ = _ := by
      rw [mul_geom_sum, ← Complex.exp_nat_mul, ← exp_add, mul_sub, ← exp_add, mul_one]
      congr 2 <;> linear_combination (z * I / 2) * hr

/-- The factor agrees with the sine quotient wherever its denominator is nonzero. -/
public theorem complexAliasFactor_eq_sin_div (s : ℕ) [NeZero s] (hs : Odd s) {z : ℂ}
    (hz : sin (z / 2) ≠ 0) :
    complexAliasFactor s z = sin ((s : ℂ) * z / 2) / ((s : ℂ) * sin (z / 2)) := by
  have hx := centeredFactor_exp_sub s hs z
  have hsin (w : ℂ) : exp (w * I) - exp (-w * I) = (2 * I) * sin w := by
    calc
      _ = ((exp (-w * I) - exp (w * I)) * I) * I := by
        rw [mul_assoc, I_mul_I, mul_neg_one, neg_sub]
      _ = _ := by rw [← two_sin]; ring
  rw [hsin, hsin] at hx
  have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  apply (eq_div_iff (mul_ne_zero hs' hz)).mpr
  apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp [I_ne_zero])
  linear_combination hx

/-- The centered offsets are integers, so the extension has period `2π`. -/
public theorem complexAliasFactor_add_period (s : ℕ) (z : ℂ) (n : ℤ) :
    complexAliasFactor s (z + n * (2 * Real.pi)) = complexAliasFactor s z := by
  unfold complexAliasFactor
  congr 1
  refine sum_congr rfl fun u _ => ?_
  let k := (u : ℤ) - (((s : ℤ) - 1) / 2)
  change exp (((u : ℂ) - (((s : ℤ) - 1) / 2 : ℤ)) * (z + n * (2 * Real.pi)) * I) = _
  have hk : (k : ℂ) = (u : ℂ) - (((s : ℤ) - 1) / 2 : ℤ) := by simp [k]
  rw [← hk, mul_add, add_mul, exp_add,
    show (k : ℂ) * ((n : ℂ) * (2 * Real.pi)) * I = ((k * n : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring,
    exp_int_mul_two_pi_mul_I, mul_one]

/-- On the real line the entire extension agrees with the alias
factor, including its values where the denominator vanishes. -/
public theorem complexAliasFactor_ofReal (s : ℕ) [NeZero s] (hs : Odd s) (p : ℝ) :
    complexAliasFactor s (p : ℂ) = (aliasFactor s p : ℂ) := by
  by_cases hp : Real.sin (p / 2) = 0
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hp
    have hp' : p = (n : ℝ) * (2 * Real.pi) := by linarith only [hn]
    have hcomp : (p : ℂ) = 0 + (n : ℂ) * (2 * Real.pi) := by rw [hp']; push_cast; ring
    rw [hcomp, complexAliasFactor_add_period]
    have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    have hzero : complexAliasFactor s 0 = 1 := by
      simp only [complexAliasFactor, mul_zero, zero_mul, exp_zero, sum_const, card_range, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ hs0]
    rw [hzero, aliasFactor, ite_eq_left hp]
    have hcos : Real.cos (s * p / 2) = Real.cos (p / 2) := by
      obtain ⟨l, hl⟩ := hs
      have he : (s : ℝ) * p / 2 = p / 2 + ((l * n : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hp', hl]
        push_cast
        ring
      rw [he, Real.cos_add_int_mul_two_pi]
    rw [hcos, div_self (Real.sin_eq_zero_iff_cos_eq.mp hp |>.elim
      (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero)), ofReal_one]
  · have hc : sin ((p : ℂ) / 2) ≠ 0 := by
      rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_sin]
      exact ofReal_ne_zero.mpr hp
    rw [complexAliasFactor_eq_sin_div s hs hc, aliasFactor, ite_eq_right hp]
    push_cast
    rfl

/-- The exponential representation bounds the central alias factor uniformly
on imaginary displacements of size `1 / s`. -/
public theorem complexAliasFactor_norm_le {s : ℕ} [NeZero s] {z : ℂ}
    (hz : |z.im| ≤ (s : ℝ)⁻¹) : ‖complexAliasFactor s z‖ ≤ Real.exp 1 := by
  let r : ℤ := ((s : ℤ) - 1) / 2
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hterm (u : ℕ) (hu : u ∈ range s) :
      ‖exp (((u : ℂ) - (r : ℂ)) * z * I)‖ ≤ Real.exp 1 := by
    have hu' := mem_range.mp hu
    have hr : 0 ≤ r ∧ r ≤ (s : ℤ) := by dsimp [r]; omega
    have h₁ : |(u : ℝ) - (r : ℝ)| ≤ s := by
      have hU : (u : ℝ) ≤ s := Nat.cast_le.mpr hu'.le
      have hR : (r : ℝ) ≤ s := by exact_mod_cast hr.2
      have hR₀ : (0 : ℝ) ≤ r := by exact_mod_cast hr.1
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) u], by linarith⟩
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
      Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, I_re, I_im,
      mul_zero, sub_zero, zero_mul, mul_one, add_zero, zero_sub]
    calc
      _ ≤ |((u : ℝ) - (r : ℝ)) * z.im| := neg_le_abs _
      _ ≤ (s : ℝ) * (s : ℝ)⁻¹ := by
        rw [abs_mul]
        exact mul_le_mul h₁ hz (abs_nonneg _) hs.le
      _ = 1 := mul_inv_cancel₀ hs.ne'
  rw [complexAliasFactor, norm_mul, norm_inv, Complex.norm_natCast]
  change (s : ℝ)⁻¹ * ‖∑ u ∈ range s, exp (((u : ℂ) - (r : ℂ)) * z * I)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hs.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (inv_nonneg.mpr hs.le)).trans_eq ?_
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

end Phi44.Proofs

module

public import Phi44.Proofs.S1314.Cubic.ReferenceKernel
public import Phi44.Proofs.S1314.Cubic.TensorFourier
import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform Fourier bounds for the conditional-mean rows

The profile decay controls each row and its first spatial moment.
For zero total momentum the recentering phases cancel, yielding the
uniform error asserted at line 4851.
-/

open Matrix Complex Finset
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem cubic_formWave_centered_phase (p x : TorusSite N) :
    formWave p x =
      exp (((2 * Real.pi / (N : ℝ) *
        ∑ d, ((p d).valMinAbs : ℝ) * ((x d).valMinAbs : ℝ) : ℝ) : ℂ) * I) := by
  let k : ℤ := ∑ d, (p d).valMinAbs * (x d).valMinAbs
  have he : (∑ d, p d * x d) = (k : ZMod N) := by
    simp [k, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
  rw [formWave_char, he, ZMod.stdAddChar_coe]
  dsimp only [k]
  push_cast
  congr 1
  ring

private theorem cubic_formWave_sub_one_le (p x : TorusSite N) :
    ‖formWave p x - 1‖ ≤ (2 * Real.pi * (cubicGridRadius p : ℝ) / (N : ℝ)) * (torusDist1 x 0 : ℝ) := by
  let a : ℝ := 2 * Real.pi / (N : ℝ) *
    ∑ d, ((p d).valMinAbs : ℝ) * ((x d).valMinAbs : ℝ)
  rw [cubic_formWave_centered_phase]
  change ‖exp ((a : ℂ) * I) - 1‖ ≤ _
  rw [mul_comm (a : ℂ)]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a)).trans ?_
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have he (d : Fin 4) : |((p d).valMinAbs : ℝ)| ≤ cubicGridRadius p := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Finset.le_sup (f := fun i : Fin 4 => (p i).valMinAbs.natAbs) (mem_univ d)
  have hx : (torusDist1 x 0 : ℝ) = ∑ d, |((x d).valMinAbs : ℝ)| := by
    simp only [torusDist1, Nat.cast_sum, Pi.zero_apply, cdist_eq_valMinAbs, sub_zero, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  rw [Real.norm_eq_abs]
  dsimp only [a]
  rw [abs_mul, abs_of_nonneg (by positivity), hx]
  calc
    _ ≤ (2 * Real.pi / (N : ℝ)) * ∑ d, |((p d).valMinAbs : ℝ) * ((x d).valMinAbs : ℝ)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 * Real.pi / (N : ℝ)) * ∑ d, (cubicGridRadius p : ℝ) * |((x d).valMinAbs : ℝ)| :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (he d) (abs_nonneg _)) (by positivity)
    _ = _ := by rw [← mul_sum]; ring

private theorem cubic_char_sub_le (p a y : TorusSite N) :
    ‖conj (formWave p y) * formWave p a - 1‖ ≤
      (2 * Real.pi * (cubicGridRadius p : ℝ) / (N : ℝ)) * (torusDist1 a y : ℝ) := by
  have hh : formWave p a = formWave p (a - y) * formWave p y := by
    rw [← cubic_formWave_add, sub_add_cancel]
  rw [hh]
  have h₁ : conj (formWave p y) * (formWave p (a - y) * formWave p y) = formWave p (a - y) := by
    rw [mul_left_comm, mul_comm (conj (formWave p y)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      cubic_formWave_norm, one_pow, Complex.ofReal_one, mul_one]
  rw [h₁]
  have he : torusDist1 (a - y) 0 = torusDist1 a y := by
    simp only [torusDist1, Pi.sub_apply, Pi.zero_apply, cdist_eq_valMinAbs, sub_zero]
  rw [← he]
  exact cubic_formWave_sub_one_le p (a - y)

@[expose] public noncomputable def cubicProfileRow {s : ℕ}
    (J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ) (x : TorusSite (s * N)) (p : TorusSite N) : ℂ :=
  (s : ℂ) * ∑ y, (J x y : ℂ) * conj (formWave p y)

private theorem cubic_decay_first_moment {c : ℝ} (hc : 0 < c) (a : TorusSite N) :
    ∑ y, (torusDist1 a y : ℝ) * Real.exp (-(c / 2) * (torusDist1 a y : ℝ)) ≤
      (4 / c) * coerciveExpMass (c / 4) := by
  have hh (y : TorusSite N) :
      (torusDist1 a y : ℝ) * Real.exp (-(c / 2) * (torusDist1 a y : ℝ)) ≤
        (4 / c) * Real.exp (-(c / 4) * torusDist a y) := by
    let d := (torusDist1 a y : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hb : d ≤ (4 / c) * Real.exp (c / 4 * d) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [Real.add_one_le_exp (c / 4 * d)]
    calc
      _ ≤ ((4 / c) * Real.exp (c / 4 * d)) * Real.exp (-(c / 2) * d) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)
      _ = (4 / c) * Real.exp (-(c / 4) * d) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_left (torusDist_le_dist1 a y) hc.le]
  refine (sum_le_sum fun y _ => hh y).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (coercive_sum_exp (c / 4) (by positivity) a) (by positivity)

/-- Each row Fourier factor is bounded and differs from its value at
zero by a uniform multiple of the momentum, after removing a coarse
translation phase. -/
public theorem cubic_profileRow_bound {s : ℕ} [NeZero s] {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ)
    (hJ : ∀ x y, |J x y| ≤ K / (s : ℝ) * Real.exp (-c * torusDist x (scaleSite s y) / (s : ℝ)))
    (x : TorusSite (s * N)) (a : TorusSite N)
    (ha : (torusDist1 x (scaleSite s a) : ℝ) ≤ 4 * (s : ℝ))
    (p : TorusSite N) :
    ‖cubicProfileRow J x p‖ ≤ K * Real.exp (2 * c) * coerciveExpMass (c / 2) ∧
    ‖cubicProfileRow J x p * formWave p a - ((s : ℝ) * (J *ᵥ fun _ => 1) x : ℝ)‖ ≤
      (K * Real.exp (2 * c) * (4 / c) * coerciveExpMass (c / 4)) *
        (2 * Real.pi * (cubicGridRadius p : ℝ) / (N : ℝ)) := by
  let B := K / (s : ℝ) * Real.exp (2 * c)
  let m := 2 * Real.pi * (cubicGridRadius p : ℝ) / (N : ℝ)
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h (y : TorusSite N) : |J x y| ≤ B * Real.exp (-(c / 2) * (torusDist1 a y : ℝ)) := by
    refine (hJ x y).trans ?_
    dsimp [B]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hh := profileDistance_ge x a y ha
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ c / 2 by positivity)
    ring_nf at hh' ⊢
    linarith only [hh']
  have he (y : TorusSite N) :
      Real.exp (-(c / 2) * (torusDist1 a y : ℝ)) ≤ Real.exp (-(c / 2) * torusDist a y) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (torusDist_le_dist1 a y) hc.le])
  constructor
  · rw [cubicProfileRow, norm_mul, Complex.norm_natCast]
    have hpt (y : TorusSite N) : ‖(J x y : ℂ) * conj (formWave p y)‖ ≤
        B * Real.exp (-(c / 2) * torusDist a y) := by
      simp only [norm_mul, Complex.norm_real, Complex.norm_conj, cubic_formWave_norm, mul_one, Real.norm_eq_abs]
      exact (h y).trans (mul_le_mul_of_nonneg_left (he y) hB)
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (fun y _ => hpt y)))
      (Nat.cast_nonneg s)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coercive_sum_exp (c / 2)
      (by positivity) a) hB) (Nat.cast_nonneg s)).trans_eq ?_
    dsimp [B]
    field_simp [hs.ne']
  · have hh :
      cubicProfileRow J x p * formWave p a - ((s : ℝ) * (J *ᵥ fun _ => 1) x : ℝ) =
        (s : ℂ) * ∑ y, (J x y : ℂ) * (conj (formWave p y) * formWave p a - 1) := by
      simp only [cubicProfileRow, Matrix.mulVec, dotProduct, mul_one, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      rw [mul_assoc, ← mul_sub]
      congr 1
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [hh, norm_mul, Complex.norm_natCast]
    have hpt (y : TorusSite N) :
        ‖(J x y : ℂ) * (conj (formWave p y) * formWave p a - 1)‖ ≤
          (B * m) * ((torusDist1 a y : ℝ) * Real.exp (-(c / 2) * (torusDist1 a y : ℝ))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (h y) (cubic_char_sub_le p a y) (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp [m]
      ring
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (fun y _ => hpt y)))
      (Nat.cast_nonneg s)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cubic_decay_first_moment hc a)
      (mul_nonneg hB hm)) (Nat.cast_nonneg s)).trans_eq ?_
    dsimp [B, m]
    field_simp [hs.ne']

end Phi44.Proofs

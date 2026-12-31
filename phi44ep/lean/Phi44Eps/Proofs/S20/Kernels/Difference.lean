module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second differences of a multiplier in one momentum

The standard bound for multipliers (`paper/phi44eps.tex`, line 8840) is proved on the torus with differences in the momentum in place of derivatives. In one coordinate the multiplier is
`h(q) = S(r²(2 - 2 cos q + b))` with `b ≥ 0`. If `S` vanishes on `[2,∞)`, then its derivative of order `m` is at most `C r^m` (`abs_iteratedDeriv_symbol_le`), and `n` second differences with the step
`η` gain `η^{2n}` (`abs_iterate_secondDiff_le`).
-/

public section

open Set
open scoped ContDiff

namespace Phi44Eps.Proofs.LowerKernel

/-- The second difference `2h(q) - h(q+η) - h(q-η)`. -/
@[expose] def secondDiff (η : ℝ) (h : ℝ → ℝ) : ℝ → ℝ := fun q => 2 * h q - h (q + η) - h (q - η)

theorem contDiff_secondDiff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (η : ℝ) : ContDiff ℝ ∞ (secondDiff η h) :=
  ((contDiff_const.mul hh).sub (hh.comp (contDiff_id.add contDiff_const))).sub (hh.comp (contDiff_id.sub contDiff_const))

private theorem iteratedDeriv_secondDiff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (η : ℝ) (m : ℕ) :
    iteratedDeriv m (secondDiff η h) = secondDiff η (iteratedDeriv m h) := by
  have hh' : ContDiff ℝ m h := hh.of_le (by exact_mod_cast le_top)
  funext q
  have h1 : ContDiff ℝ m fun q => 2 * h q := contDiff_const.mul hh'
  have h2 : ContDiff ℝ m fun q => h (q + η) := hh'.comp (contDiff_id.add contDiff_const)
  have h3 : ContDiff ℝ m fun q => h (q - η) := hh'.comp (contDiff_id.sub contDiff_const)
  change iteratedDeriv m (((fun q => 2 * h q) - fun q => h (q + η)) - fun q => h (q - η)) q = _
  rw [iteratedDeriv_sub (f := (fun q => 2 * h q) - fun q => h (q + η)) (h1.sub h2).contDiffAt h3.contDiffAt, iteratedDeriv_sub h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const, secondDiff]

/-- One second difference. -/
private theorem abs_secondDiff_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {η B : ℝ} (hη : 0 ≤ η) (hB : ∀ q, |iteratedDeriv 2 h q| ≤ B) (q : ℝ) :
    |secondDiff η h q| ≤ η ^ 2 * B := by
  have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv h) := by
    have := hh.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hlip (a b : ℝ) : |deriv h a - deriv h b| ≤ B * |a - b| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv h) (s := univ) (x := b) (y := a) (C := B) (fun x _ => hd2 x)
      (fun x _ => by
        have := hB x
        rwa [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at this) convex_univ (mem_univ _) (mem_univ _)
    simpa only [Real.norm_eq_abs] using this
  have h1 (q : ℝ) : HasDerivAt (fun q => h (q + η) - h q) (deriv h (q + η) - deriv h q) q :=
    ((hd (q + η)).hasDerivAt.comp_add_const q η).sub (hd q).hasDerivAt
  have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun q => h (q + η) - h q) (s := univ) (x := q - η) (y := q) (C := B * η)
    (fun x _ => (h1 x).differentiableAt) (fun x _ => by
      rw [(h1 x).deriv, Real.norm_eq_abs]
      refine (hlip _ _).trans_eq ?_
      rw [add_sub_cancel_left, abs_of_nonneg hη]) convex_univ (mem_univ _) (mem_univ _)
  rw [sub_add_cancel, sub_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη] at h2
  refine le_of_eq_of_le ?_ (h2.trans_eq (by ring))
  rw [← abs_neg]
  congr 1
  simp only [secondDiff]
  ring

/-- `n` second differences. -/
theorem abs_iterate_secondDiff_le {η : ℝ} (hη : 0 ≤ η) (n : ℕ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {B : ℝ}
    (hB : ∀ q, |iteratedDeriv (2 * n) h q| ≤ B) (q : ℝ) : |(secondDiff η)^[n] h q| ≤ (η ^ 2) ^ n * B := by
  induction n generalizing h B q with
  | zero => simpa using hB q
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (contDiff_secondDiff hh η) (B := η ^ 2 * B) (fun q => ?_) q).trans_eq (by ring)
    rw [iteratedDeriv_secondDiff hh]
    refine abs_secondDiff_le (h := iteratedDeriv (2 * n) h) ?_ hη (fun q => ?_) q
    · rw [iteratedDeriv_eq_iterate]
      exact_mod_cast contDiff_infty.mp (hh.iterate_deriv (2 * n)) 2
    · have := hB q
      rwa [show 2 * (n + 1) = 2 + 2 * n by ring, iteratedDeriv_eq_iterate, Function.iterate_add_apply, ← iteratedDeriv_eq_iterate,
        ← iteratedDeriv_eq_iterate] at this

private theorem abs_iteratedDeriv_cos_le (n : ℕ) (q : ℝ) : |iteratedDeriv n Real.cos q| ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_cos_le_one q
  · rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_sin_le_one q

/-- The derivatives of the multiplier in one momentum: each costs at most `3r`. -/
theorem abs_iteratedDeriv_symbol_le {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (h2 : ∀ u, 2 ≤ u → S u = 0) {r b A : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b) (m : ℕ)
    (hA : ∀ i ≤ m, ∀ u ∈ Icc (0 : ℝ) 2, |iteratedDeriv i S u| ≤ A) (q : ℝ) :
    |iteratedDeriv m (fun q => S (r ^ 2 * (2 * (1 - Real.cos q) + b))) q| ≤ m.factorial * A * (3 * r) ^ m := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (Nat.zero_le _) 0 (by simp))
  set a : ℝ → ℝ := fun q => r ^ 2 * (2 * (1 - Real.cos q) + b) with ha
  have hac : ContDiff ℝ ∞ a := contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).add contDiff_const)
  have ha0 : 0 ≤ a q := mul_nonneg (sq_nonneg r) (add_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one q))) hb)
  by_cases hq : a q ≤ 2
  · have hmain := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := S) (f := a) (n := m) (N := ∞) hS hac (by exact_mod_cast le_top) q (C := A) (D := 3 * r)
      (fun i hi => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hA i hi _ ⟨ha0, hq⟩) fun i hi1 _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      have he : a = fun q => r ^ 2 * (2 + b) - 2 * r ^ 2 * Real.cos q := by
        funext q
        simp only [ha]
        ring
      have hi0 : 0 < i := hi1
      rw [he, iteratedDeriv_const_sub hi0, iteratedDeriv_neg, iteratedDeriv_const_mul_field, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * r ^ 2)]
      rcases Nat.lt_or_ge 1 i with h | h
      · calc 2 * r ^ 2 * |iteratedDeriv i Real.cos q| ≤ 2 * r ^ 2 * 1 := by
              gcongr
              exact abs_iteratedDeriv_cos_le i q
          _ ≤ (3 * r) ^ 2 := by nlinarith [sq_nonneg r]
          _ ≤ (3 * r) ^ i := pow_le_pow_right₀ (by linarith) h
      · have hi : i = 1 := le_antisymm h hi1
        subst hi
        rw [iteratedDeriv_one, Real.deriv_cos', abs_neg, pow_one]
        have h1 : r ^ 2 * Real.sin q ^ 2 ≤ 2 := by
          refine le_trans ?_ hq
          simp only [ha]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
          nlinarith [Real.sin_sq_add_cos_sq q, Real.cos_le_one q, sq_nonneg (1 - Real.cos q)]
        have h3 : r * |Real.sin q| ≤ 3 / 2 := by
          refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
          rw [mul_pow, sq_abs]
          linarith
        nlinarith
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hmain
    exact hmain
  · have hev : (fun q => S (a q)) =ᶠ[nhds q] fun _ => (0 : ℝ) := by
      filter_upwards [hac.continuous.continuousAt.eventually (lt_mem_nhds (not_le.mp hq))] with q' hq'
      exact h2 _ (le_of_lt hq')
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hev, iteratedDeriv_fun_const_zero, abs_zero]
    positivity

end Phi44Eps.Proofs.LowerKernel

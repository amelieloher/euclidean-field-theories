module

public import Phi44Eps.Statements.Foundations.FndA.Calculus
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Landau's inequality and almost additive functions

Paper `paper/phi44eps.tex`, lines 2824 and 5285. `abs_taylor_two_le` is Taylor's formula of order two on `[0,1]` with a bound of the second derivative; it is used
again for the midpoint rule. Landau's inequality: Taylor at `t ± s` gives `0 ≤ M₂s² - 2f'(t)s + 2M₀` for every real `s`, so the discriminant is not positive.
Almost additive functions: `(f(s) - C)/s ≤ (f(t) + C)/t` for all `s, t > 0`, and every number between the two sides is a slope.
-/

public section

open Set

namespace Phi44Eps.Proofs

namespace FndCalculus

private theorem taylor_two_le {g g' g'' : ℝ → ℝ} {K : ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, g'' t ≤ K) : g 1 - g 0 - g' 0 ≤ K / 2 := by
  have h1 : ∀ t, HasDerivAt (fun t => K * t - g' t) (K - g'' t) t := fun t =>
    (((hasDerivAt_id t).const_mul K).sub (hg' t)).congr_deriv (by simp)
  have h2 : ∀ t, HasDerivAt (fun t => K / 2 * t ^ 2 + g' 0 * t - g t) (K * t + g' 0 - g' t) t := fun t => by
    have h := (((hasDerivAt_pow 2 t).const_mul (K / 2)).add ((hasDerivAt_id t).const_mul (g' 0))).sub (hg t)
    refine h.congr_deriv ?_
    simp
    ring
  have m1 : MonotoneOn (fun t => K * t - g' t) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun t _ => (h1 t).continuousAt.continuousWithinAt)
      (fun t _ => (h1 t).hasDerivWithinAt) fun t ht => sub_nonneg.2 (hK t (interior_subset ht))
  have m2 : MonotoneOn (fun t => K / 2 * t ^ 2 + g' 0 * t - g t) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun t _ => (h2 t).continuousAt.continuousWithinAt)
      (fun t _ => (h2 t).hasDerivWithinAt) fun t ht => by
        have ht' := interior_subset ht
        have := m1 (left_mem_Icc.2 zero_le_one) ht' ht'.1
        simp only [mul_zero, zero_sub] at this
        linarith
  have := m2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  norm_num at this
  linarith

/-- Taylor's formula of order two on `[0,1]`. -/
theorem abs_taylor_two_le {g g' g'' : ℝ → ℝ} {K : ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, |g'' t| ≤ K) : |g 1 - g 0 - g' 0| ≤ K / 2 := by
  have h1 := taylor_two_le hg hg' fun t ht => (abs_le.1 (hK t ht)).2
  have h2 := taylor_two_le (fun t => (hg t).neg) (fun t => (hg' t).neg) (K := K) fun t ht => by
    linarith [(abs_le.1 (hK t ht)).1]
  simp only [Pi.neg_apply] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

private theorem natCast_mul_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |f (s + t) - f s - f t| ≤ C) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    |f (n * s) - n * f s| ≤ (n + 1) * C := by
  induction n with
  | zero =>
    have := h 0 0 le_rfl le_rfl
    simp only [add_zero, sub_self, zero_sub, abs_neg] at this
    simpa using this
  | succ n ih =>
    have h1 := h (n * s) s (by positivity) hs
    have e : ((n + 1 : ℕ) : ℝ) * s = n * s + s := by push_cast; ring
    rw [e]
    push_cast
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, ih.1, ih.2]

private theorem slope_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |f (s + t) - f s - f t| ≤ C)
    (hb : ∀ b : ℝ, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) b, |f s| ≤ M) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (f s - C) / s ≤ (f t + C) / t := by
  obtain ⟨M, hM⟩ := hb t
  have key : ∀ n : ℕ, (n : ℝ) * ((f s - C) - s / t * (f t + C)) ≤ |f t + C| + M + 3 * C := by
    intro n
    have hx : 0 ≤ (n : ℝ) * s / t := by positivity
    set m : ℕ := ⌊(n : ℝ) * s / t⌋₊ with hm
    have m1 : (m : ℝ) ≤ n * s / t := Nat.floor_le hx
    have m2 : (n : ℝ) * s / t < m + 1 := Nat.lt_floor_add_one _
    have r1 : (m : ℝ) * t ≤ n * s := (le_div_iff₀ ht).1 m1
    have r2 : (n : ℝ) * s < (m + 1) * t := (div_lt_iff₀ ht).1 m2
    have a1 := abs_le.1 (natCast_mul_le h hs.le n)
    have a2 := abs_le.1 (natCast_mul_le h ht.le m)
    have a3 := abs_le.1 (h (m * t) (n * s - m * t) (by positivity) (by linarith))
    have a4 := abs_le.1 (hM (n * s - m * t) ⟨by linarith, by linarith⟩)
    rw [add_sub_cancel] at a3
    have a5 : (m : ℝ) * (f t + C) ≤ n * s / t * (f t + C) + |f t + C| := by
      have := le_abs_self ((m - n * s / t) * (f t + C))
      rw [abs_mul] at this
      have h1 : |(m : ℝ) - n * s / t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (f t + C))
      linarith
    have e : (n : ℝ) * (s / t * (f t + C)) = n * s / t * (f t + C) := by ring
    rw [mul_sub, e]
    linarith [a1.1, a2.2, a3.2, a4.2]
  have hle : (f s - C) - s / t * (f t + C) ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((|f t + C| + M + 3 * C) / ((f s - C) - s / t * (f t + C)))
    rw [div_lt_iff₀ hpos] at hn
    exact absurd (key n) (not_le.2 hn)
  rw [div_le_iff₀ hs]
  calc f s - C ≤ s / t * (f t + C) := by linarith
    _ = (f t + C) / t * s := by ring

end FndCalculus

open FndCalculus

/-- Landau's inequality on the line (line 2824). -/
theorem landauInequality : LandauInequality.Stmt := by
  intro f f' f'' M₀ M₂ hf hf' h0 h2 t
  have tay : ∀ s : ℝ, |f (t + s) - f t - s * f' t| ≤ s ^ 2 * M₂ / 2 := by
    intro s
    have hl : ∀ r : ℝ, HasDerivAt (fun r => t + r * s) s r := fun r => by
      simpa using ((hasDerivAt_id r).mul_const s).const_add t
    have d1 : ∀ r : ℝ, HasDerivAt (fun r => f (t + r * s)) (s * f' (t + r * s)) r := fun r =>
      ((hf (t + r * s)).comp r (hl r)).congr_deriv (mul_comm _ _)
    have d2 : ∀ r : ℝ, HasDerivAt (fun r => s * f' (t + r * s)) (s ^ 2 * f'' (t + r * s)) r := fun r =>
      (((hf' (t + r * s)).comp r (hl r)).const_mul s).congr_deriv (by ring)
    have := abs_taylor_two_le d1 d2 (K := s ^ 2 * M₂) fun r _ => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact mul_le_mul_of_nonneg_left (h2 _) (sq_nonneg s)
    simpa using this
  have hq : ∀ s : ℝ, 0 ≤ M₂ * (s * s) + (-2 * f' t) * s + 2 * M₀ := by
    intro s
    have a1 := abs_le.1 (tay s)
    have a2 := abs_le.1 (tay (-s))
    have a3 := abs_le.1 (h0 (t + s))
    have a4 := abs_le.1 (h0 (t + -s))
    nlinarith [a1.1, a2.2, a3.2, a4.1]
  have := discrim_le_zero hq
  rw [discrim] at this
  linarith

/-- Almost additive functions are almost linear (line 5285). -/
theorem almostAdditive : AlmostAdditive.Stmt := by
  intro f C h hb
  let S : Set ℝ := (fun s => (f s - C) / s) '' Ioi 0
  have hne : S.Nonempty := ⟨_, 1, one_pos, rfl⟩
  have hbd : BddAbove S := ⟨(f 1 + C) / 1, by
    rintro _ ⟨s, hs, rfl⟩
    exact slope_le h hb hs one_pos⟩
  refine ⟨sSup S, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · have := h 0 0 le_rfl le_rfl
    simpa using this
  · have h1 : (f s - C) / s ≤ sSup S := le_csSup hbd ⟨s, hs, rfl⟩
    have h2 : sSup S ≤ (f s + C) / s := csSup_le hne (by
      rintro _ ⟨t, ht, rfl⟩
      exact slope_le h hb ht hs)
    rw [div_le_iff₀ hs] at h1
    rw [le_div_iff₀ hs] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

end Phi44Eps.Proofs

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import YMFlow.Lib.Laplace.Laplace02

/-!
# Asymptotic expansions in powers of `β^{-1/2}` are unique

If `|Σ_{j≤J} s^j a_j| ≤ C s^{J+1}` for `0 < s ≤ s₀`, then `a_0 = ⋯ = a_J = 0`; in the variable `β = s^{-2}`,
two expansions of one function to the order `J` have the same coefficients (08:280, "Asymptotic expansions
are unique").
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

/-- A number bounded by `s K` for all small `s > 0` is zero. -/
theorem eq_zero_of_le_mul {x s₀ K : ℝ} (hs₀ : 0 < s₀) (h : ∀ s, 0 < s → s ≤ s₀ → |x| ≤ s * K) :
    x = 0 := by
  by_contra hx
  have hxp : 0 < |x| := abs_pos.2 hx
  have hK : 0 < K := by
    have := h s₀ hs₀ le_rfl
    by_contra hK; push Not at hK
    nlinarith
  set s := min s₀ (|x| / (2 * K))
  have hs : 0 < s := lt_min hs₀ (by positivity)
  have h1 := h s hs (min_le_left _ _)
  have h2 : s * K ≤ |x| / 2 := by
    have : s ≤ |x| / (2 * K) := min_le_right _ _
    calc s * K ≤ |x| / (2 * K) * K := by gcongr
      _ = |x| / 2 := by field_simp
  linarith

theorem abs_sum_le_mul {J : ℕ} (a : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |∑ j ∈ range J, s ^ (j + 1) * a (j + 1)| ≤ s * ∑ j ∈ range J, |a (j + 1)| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs _), pow_succ']
  have : s ^ j ≤ 1 := pow_le_one₀ hs hs1
  have := abs_nonneg (a (j + 1))
  nlinarith [mul_le_mul_of_nonneg_left this hs]

/-- Uniqueness in the variable `s`. -/
theorem coeff_eq_zero_of_bound : ∀ (J : ℕ) (a : ℕ → ℝ) (C s₀ : ℝ), 0 < s₀ →
    (∀ s, 0 < s → s ≤ s₀ → |∑ j ∈ range (J + 1), s ^ j * a j| ≤ C * s ^ (J + 1)) →
    ∀ j ≤ J, a j = 0 := by
  intro J
  induction J with
  | zero =>
    intro a C s₀ hs₀ h j hj
    obtain rfl : j = 0 := by omega
    refine eq_zero_of_le_mul hs₀ (K := |C|) fun s hs hss => ?_
    have := h s hs hss
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, pow_one] at this
    exact this.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self C) hs.le)
  | succ J ih =>
    intro a C s₀ hs₀ h
    have hsplit : ∀ s, ∑ j ∈ range (J + 1 + 1), s ^ j * a j =
        a 0 + s * ∑ j ∈ range (J + 1), s ^ j * a (j + 1) := by
      intro s
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, one_mul, pow_succ]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have ha0 : a 0 = 0 := by
      refine eq_zero_of_le_mul (lt_min hs₀ one_pos) (K := |C| + ∑ j ∈ range (J + 1), |a (j + 1)|)
        fun s hs hss => ?_
      have hs1 : s ≤ 1 := hss.trans (min_le_right _ _)
      have h1 := h s hs (hss.trans (min_le_left _ _))
      rw [sum_range_succ'] at h1
      simp only [pow_zero, one_mul] at h1
      have h2 := abs_sum_le_mul (J := J + 1) a hs.le hs1
      have h3 : |C * s ^ (J + 1 + 1)| ≤ s * |C| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hs.le _), pow_succ, mul_comm (s ^ (J + 1)) s]
        have : s ^ (J + 1) ≤ 1 := pow_le_one₀ hs.le hs1
        nlinarith [abs_nonneg C, mul_le_mul_of_nonneg_left this (abs_nonneg C)]
      have h4 : |a 0| ≤ |∑ j ∈ range (J + 1), s ^ (j + 1) * a (j + 1) + a 0| +
          |∑ j ∈ range (J + 1), s ^ (j + 1) * a (j + 1)| := by
        have := abs_sub (∑ j ∈ range (J + 1), s ^ (j + 1) * a (j + 1) + a 0)
          (∑ j ∈ range (J + 1), s ^ (j + 1) * a (j + 1))
        simp only [add_sub_cancel_left] at this
        exact this
      have h5 : C * s ^ (J + 1 + 1) ≤ |C * s ^ (J + 1 + 1)| := le_abs_self _
      nlinarith
    have hrest := ih (fun j => a (j + 1)) C s₀ hs₀ fun s hs hss => by
      have h1 := h s hs hss
      rw [hsplit, ha0, zero_add, abs_mul, abs_of_pos hs, pow_succ' s (J + 1)] at h1
      have h2 : s * |∑ j ∈ range (J + 1), s ^ j * a (j + 1)| ≤ s * (C * s ^ (J + 1)) := by
        linarith
      exact le_of_mul_le_mul_left h2 hs
    intro j hj
    rcases j with _ | j
    · exact ha0
    · exact hrest j (by omega)

/-- Uniqueness in the variable `β`: two expansions of one function `F` to the order `J`. -/
theorem expansion_unique {F : ℝ → ℝ} {a a' : ℕ → ℝ} {J : ℕ} {C C' β₀ β₀' : ℝ} (hβ₀ : 0 < β₀)
    (h : ∀ β, β₀ ≤ β → |F β - ∑ j ∈ range (J + 1), β ^ (-(j : ℝ) / 2) * a j| ≤
      C * β ^ (-((J : ℝ) + 1) / 2))
    (h' : ∀ β, β₀' ≤ β → |F β - ∑ j ∈ range (J + 1), β ^ (-(j : ℝ) / 2) * a' j| ≤
      C' * β ^ (-((J : ℝ) + 1) / 2)) :
    ∀ j ≤ J, a j = a' j := by
  set B := max β₀ β₀'
  have hB : 0 < B := lt_max_of_lt_left hβ₀
  have key := coeff_eq_zero_of_bound J (fun j => a j - a' j) (C + C') (B ^ (-(1 : ℝ) / 2))
    (Real.rpow_pos_of_pos hB _) fun s hs hss => ?_
  · intro j hj
    exact sub_eq_zero.1 (key j hj)
  set β := s ^ (-(2 : ℝ)) with hβ
  have hβpos : 0 < β := Real.rpow_pos_of_pos hs _
  have hsβ : β ^ (-(1 : ℝ) / 2) = s := by
    rw [hβ, ← Real.rpow_mul hs.le]
    norm_num
  have hBβ : B ≤ β := by
    have h1 : (B ^ (-(1 : ℝ) / 2)) ^ (-(2 : ℝ)) = B := by
      rw [← Real.rpow_mul hB.le]; norm_num
    rw [← h1, hβ]
    exact Real.rpow_le_rpow_of_nonpos hs hss (by norm_num)
  have hpow : ∀ j : ℕ, β ^ (-(j : ℝ) / 2) = s ^ j := fun j => by
    rw [Lib.Laplace.beta_pow_j hβpos, hsβ]
  have hJ : β ^ (-((J : ℝ) + 1) / 2) = s ^ (J + 1) := by
    have := hpow (J + 1)
    rwa [Nat.cast_add, Nat.cast_one] at this
  have h1 := h β ((le_max_left _ _).trans hBβ)
  have h2 := h' β ((le_max_right _ _).trans hBβ)
  simp only [hpow, hJ] at h1 h2
  have e : ∑ j ∈ range (J + 1), s ^ j * (a j - a' j) =
      (F β - ∑ j ∈ range (J + 1), s ^ j * a' j) - (F β - ∑ j ∈ range (J + 1), s ^ j * a j) := by
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

end YMFlow.M2.Proofs.Output

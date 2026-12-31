module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Finite exponential Taylor polynomials
The odd truncation and uniform derivative bounds used in P2:L5362.
-/

public section

open Finset Set

namespace SigmaModel.EntropyCumulant

/-- A Taylor polynomial with specified derivatives at zero. -/
@[expose] noncomputable def momentTaylor (N : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), (a j / (j.factorial : ℝ)) * r ^ j

theorem momentTaylor_smooth (N : ℕ) (a : ℕ → ℝ) :
    ContDiff ℝ (⊤ : WithTop ENat) (momentTaylor N a) := by
  unfold momentTaylor
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j)

theorem momentTaylor_deriv (N : ℕ) (a : ℕ → ℝ) (k : ℕ) (r : ℝ) :
    iteratedDeriv k (momentTaylor N a) r =
      ∑ j ∈ range (N + 1),
        (a j / (j.factorial : ℝ)) * ((j.descFactorial k : ℝ) * r ^ (j - k)) := by
  unfold momentTaylor
  rw [iteratedDeriv_fun_sum (fun j _ =>
    (contDiff_const.mul (contDiff_id.pow j)).contDiffAt)]
  apply sum_congr rfl
  intro j _
  rw [iteratedDeriv_const_mul _ (contDiff_id.pow j).contDiffAt, iteratedDeriv_pow]

theorem momentTaylor_deriv_zero {N k : ℕ} (a : ℕ → ℝ) (hk : k ≤ N) :
    iteratedDeriv k (momentTaylor N a) 0 = a k := by
  unfold momentTaylor
  rw [iteratedDeriv_fun_sum (fun j _ =>
    (contDiff_const.mul (contDiff_id.pow j)).contDiffAt)]
  rw [sum_eq_single k]
  · rw [iteratedDeriv_const_mul _ (contDiff_id.pow k).contDiffAt,
      iteratedDeriv_fun_pow_zero]
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  · intro j _ hj
    rw [iteratedDeriv_const_mul _ (contDiff_id.pow j).contDiffAt,
      iteratedDeriv_fun_pow_zero]
    simp [Ne.symm hj]
  · simp [hk]

theorem momentTaylor_zero (N : ℕ) (a : ℕ → ℝ) : momentTaylor N a 0 = a 0 := by
  simpa using momentTaylor_deriv_zero a (Nat.zero_le N)

theorem momentTaylor_pos {N : ℕ} {a : ℕ → ℝ} (h₀ : a 0 = 1)
    (ha : ∀ j ≤ N, |a j| ≤ 2) {r : ℝ}
    (hr : |r| ≤ 1 / (4 * (N + 1 : ℝ))) : 1 / 2 ≤ momentTaylor N a r := by
  have hN : (1 : ℝ) ≤ N + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hr₁ : |r| ≤ 1 := hr.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith)
  unfold momentTaylor
  rw [sum_range_succ', h₀]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  have h : |∑ j ∈ range N, a (j + 1) / ((j + 1).factorial : ℝ) * r ^ (j + 1)| ≤
      (N : ℝ) * (2 * |r|) := by
    calc
      _ ≤ ∑ j ∈ range N, |a (j + 1) / ((j + 1).factorial : ℝ) * r ^ (j + 1)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range N, 2 * |r| := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((j + 1).factorial)), abs_pow]
        have hf : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (j + 1)
        have hpow : |r| ^ (j + 1) ≤ |r| := by
          rw [pow_succ]
          exact mul_le_of_le_one_left (abs_nonneg r) (pow_le_one₀ (abs_nonneg r) hr₁)
        apply mul_le_mul
        · exact (div_le_iff₀ (by positivity)).mpr
            ((ha _ (Nat.succ_le_of_lt (mem_range.mp hj))).trans (by linarith))
        · exact hpow
        · positivity
        · norm_num
      _ = _ := by simp [nsmul_eq_mul]
  have hsmall := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (N + 1 : ℝ))).mp hr
  have hle : (N : ℝ) * (2 * |r|) ≤ 1 / 2 := by
    nlinarith [abs_nonneg r]
  have hl := (abs_le.mp h).1
  linarith

theorem momentTaylor_deriv_bound {N : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j ≤ N, |a j| ≤ 2) {k : ℕ} {r : ℝ} (hr : |r| ≤ 1) :
    |iteratedDeriv k (momentTaylor N a) r| ≤
      (N + 1 : ℝ) * (2 * (N + 1 : ℝ) ^ k) := by
  rw [momentTaylor_deriv]
  calc
    _ ≤ ∑ j ∈ range (N + 1),
      |(a j / (j.factorial : ℝ)) * ((j.descFactorial k : ℝ) * r ^ (j - k))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range (N + 1), 2 * (N + 1 : ℝ) ^ k := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j.descFactorial k))]
      have hf : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hdesc : (j.descFactorial k : ℝ) ≤ (N + 1 : ℝ) ^ k := by
        calc
          _ ≤ (j : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow j k
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            exact_mod_cast (mem_range.mp hj).le) _
      have hpow := pow_le_one₀ (abs_nonneg r) hr (n := j - k)
      apply mul_le_mul
      · exact (div_le_iff₀ (by positivity)).mpr
          ((ha _ (by simpa using mem_range.mp hj)).trans (by linarith))
      · exact (mul_le_of_le_one_right (by positivity) hpow).trans hdesc
      · positivity
      · norm_num
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]

/-- The scalar Taylor evaluation at zero, in ordinary derivatives. -/
theorem taylor_zero_eq_sum {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (h₀ : 0 ∈ s) {n : ℕ} (hf : ContDiffAt ℝ n f 0) (x : ℝ) :
    taylorWithinEval f n s 0 x =
      ∑ k ∈ range (n + 1), iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero => simp [taylorWithinEval, taylorWithin, taylorCoeffWithin]
  | succ n ih =>
    rw [taylorWithinEval_succ, sum_range_succ, ih (hf.of_le (by exact_mod_cast Nat.le_succ n))]
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hf h₀]
    simp only [sub_zero, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

/-- An odd exponential Taylor truncation is a global lower bound. -/
theorem exp_odd_taylor_le (m : ℕ) (x : ℝ) :
    (∑ k ∈ range (2 * m + 2), x ^ k / (k.factorial : ℝ)) ≤ Real.exp x := by
  by_cases hx : x = 0
  · subst x
    rw [sum_range_succ']
    simp
  have he (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
    simpa using iteratedDeriv_exp_const_mul k 1
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 2 * m + 1) (x₀ := 0) (x := x) (Ne.symm hx)
    Real.contDiff_exp.contDiffOn
  rw [taylor_zero_eq_sum (uniqueDiffOn_uIcc (Ne.symm hx)) (by simp)
    Real.contDiff_exp.contDiffAt] at hz
  simp only [he, Real.exp_zero, one_mul, sub_zero] at hz
  have hpow : 0 ≤ x ^ (2 * m + 1 + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
    positivity
  linarith [show 0 ≤ Real.exp z * x ^ (2 * m + 1 + 1) /
    ((2 * m + 1 + 1).factorial : ℝ) by positivity]

end SigmaModel.EntropyCumulant

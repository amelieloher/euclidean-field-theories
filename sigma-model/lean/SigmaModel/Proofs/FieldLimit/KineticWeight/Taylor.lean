module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Fourth-order centered Taylor bound, used by FieldKineticWeight at L8062–L8065. -/

public section

open Set

namespace SigmaModel.FieldKineticWeight

/-- Taylor's theorem on a line segment, with the derivatives written as multilinear maps. -/
theorem rayTaylor3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 4 f) (x a : E) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 4 f (x + t • a)‖ ≤ M) :
    |f (x + a) - ∑ j ∈ Finset.range 4,
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f x (fun _ => a)| ≤ M * ‖a‖ ^ 4 := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  let g : ℝ → ℝ := (fun y => f (y + x)) ∘ A
  have hg : ContDiff ℝ 4 g := (hf.comp (contDiff_id.add contDiff_const)).comp A.contDiff
  have hD (j : ℕ) (hj : j ≤ 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j g (Icc 0 1) t =
        iteratedFDeriv ℝ j f (x + t • a) (fun _ => a) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.contDiffAt.of_le (by exact_mod_cast hj)) ht, iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ j ((fun y => f (y + x)) ∘ A) t (fun _ => 1) = _
    have hc : ContDiff ℝ 4 (fun y : E => f (y + x)) :=
      hf.comp (contDiff_id.add contDiff_const)
    rw [A.iteratedFDeriv_comp_right hc _ (by exact_mod_cast hj),
      iteratedFDeriv_comp_add_right']
    simp [A, add_comm]
  have hb := taylor_mean_remainder_bound (n := 3) (C := M * ‖a‖ ^ 4)
    zero_le_one hg.contDiffOn (right_mem_Icc.mpr zero_le_one) (fun t ht => by
      rw [hD 4 (by decide) t ht]
      exact ((iteratedFDeriv ℝ 4 f (x + t • a)).le_opNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_right (hM t ht) (pow_nonneg (norm_nonneg a) 4)))
  have he : taylorWithinEval g 3 (Icc 0 1) 0 1 =
      ∑ j ∈ Finset.range 4, (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f x (fun _ => a) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hD j (by have := Finset.mem_range.mp hj; omega) 0 (left_mem_Icc.mpr zero_le_one)]
    simp
  rw [he] at hb
  have hM₀ := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  simp only [sub_zero, one_pow, mul_one, Real.norm_eq_abs] at hb
  have ha : g 1 = f (x + a) := by simp [g, A, add_comm]
  rw [ha] at hb
  exact hb.trans (div_le_self (by positivity) (by norm_num))

private theorem diag_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (j : ℕ) (x a : E) :
    iteratedFDeriv ℝ j f x (fun _ => -a) =
      (-1 : ℝ) ^ j * iteratedFDeriv ℝ j f x (fun _ => a) := by
  have h := (iteratedFDeriv ℝ j f x).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => a)
  simpa using h

/-- The even part of the Taylor expansion has only its constant and quadratic terms. -/
theorem centeredTaylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 4 f) (x a : E) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 4 f (x + t • a)‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 4 f (x + t • (-a))‖ ≤ M) :
    |(f (x + a) + f (x - a)) / 2 - f x -
      iteratedFDeriv ℝ 2 f x (fun _ => a) / 2| ≤ M * ‖a‖ ^ 4 := by
  have hp := rayTaylor3 hf x a M (fun t ht => (hM t ht).1)
  have hn := rayTaylor3 hf x (-a) M (fun t ht => (hM t ht).2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, diag_neg,
    iteratedFDeriv_zero_apply, norm_neg] at hp hn
  norm_num at hp hn
  rw [← sub_eq_add_neg] at hn
  rw [abs_le] at hp hn ⊢
  constructor <;> linarith only [hp.1, hp.2, hn.1, hn.2]

end SigmaModel.FieldKineticWeight

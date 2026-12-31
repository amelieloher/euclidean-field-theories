module

public import SigmaModel.Proofs.Drift.Ward.Jets
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# RegularNinthDerivative: general lemmas on derivatives along lines (P2:L2697–2706)

Nothing here depends on the model. The proof of `RegularNinthDerivative` does not use these
lemmas.

* `measurable_remainder`: an integral remainder is measurable in its endpoint.
* `growth`: a bound at `1` from the ninth derivative on `[0,1]` and the values near `0`.
* `line_deriv`: derivatives along a line.
-/

@[expose] public section

open scoped Nat
open Set MeasureTheory Polynomial

namespace SigmaModel.RegularNinthDerivative

theorem measurable_remainder {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (fun s => ∫ r in (0 : ℝ)..s, (s - r) * h r) := by
  have hf : Measurable (fun p : ℝ × ℝ => (p.1 - p.2) * h p.2) :=
    (measurable_fst.sub measurable_snd).mul (hh.comp measurable_snd)
  have h1 : Measurable (fun s => ∫ r in Ioc 0 s, (s - r) * h r) := by
    have h2 : Measurable (fun p : ℝ × ℝ =>
        if 0 < p.2 ∧ p.2 ≤ p.1 then (p.1 - p.2) * h p.2 else 0) :=
      Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)) hf measurable_const
    have h3 := (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have h4 : (fun s => ∫ r in Ioc 0 s, (s - r) * h r) =
        fun s => ∫ r, if 0 < r ∧ r ≤ s then (s - r) * h r else 0 := by
      funext s
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun r => by simp only [indicator_apply, mem_Ioc])
    rw [h4]
    exact h3
  have h1' : Measurable (fun s => ∫ r in Ioc s 0, (s - r) * h r) := by
    have h2 : Measurable (fun p : ℝ × ℝ =>
        if p.1 < p.2 ∧ p.2 ≤ 0 then (p.1 - p.2) * h p.2 else 0) :=
      Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)) hf measurable_const
    have h3 := (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have h4 : (fun s => ∫ r in Ioc s 0, (s - r) * h r) =
        fun s => ∫ r, if s < r ∧ r ≤ 0 then (s - r) * h r else 0 := by
      funext s
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun r => by simp only [indicator_apply, mem_Ioc])
    rw [h4]
    exact h3
  exact h1.sub h1'

/-- A bound at `1` from a bound on the ninth derivative on `[0,1]` and a bound of the function near
`0`. -/
theorem growth {s0 : ℝ} (hs0 : 0 < s0) (hs1 : s0 ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → ℝ) (M B : ℝ),
      (∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 9 f y) →
      (∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 9 f y| ≤ M) →
      (∀ y ∈ Icc 0 s0, |f y| ≤ B) → f 1 ≤ K * (B + M) + M := by
  set node : ℕ → ℝ := fun i => s0 * i / 8 with hnode
  have hinj : Set.InjOn node (Finset.range 9) := by
    intro i _ j _ h
    simp only [hnode] at h
    have h1 : s0 * (i : ℝ) = s0 * j := by linarith
    exact_mod_cast mul_left_cancel₀ hs0.ne' h1
  refine ⟨∑ i ∈ Finset.range 9, |(Lagrange.basis (Finset.range 9) node i).eval 1|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun f M B hf hM hB => ?_⟩
  set c : ℕ → ℝ := fun k => (k ! : ℝ)⁻¹ * iteratedDerivWithin k f (Icc 0 1) 0 with hc
  set P : ℝ[X] := ∑ k : Fin 9, Polynomial.C (c k) * X ^ (k : ℕ) with hP
  have heval (x : ℝ) : P.eval x = taylorWithinEval f 8 (Icc 0 1) 0 x := by
    rw [taylor_within_apply, hP, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range (fun k => ((k ! : ℝ)⁻¹ * (x - 0) ^ k) •
        iteratedDerivWithin k f (Icc 0 1) 0) (8 + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, hc, smul_eq_mul, sub_zero]
    ring
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 h01)
  have hrem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |f x - P.eval x| ≤ M := by
    have h9 : ((8 : ℕ) : WithTop ℕ∞) + 1 = 9 := by norm_num
    have h := taylor_mean_remainder_bound (f := f) (a := 0) (b := 1) (C := M) (x := x) (n := 8)
      zero_le_one (by
        rw [h9]
        exact fun y hy => (hf y hy).contDiffWithinAt) hx (fun y hy => by
        have h1 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc one_pos) (hf y hy) hy
        change ‖iteratedDerivWithin 9 f (Icc 0 1) y‖ ≤ M
        rw [h1, Real.norm_eq_abs]
        exact hM y hy)
    rw [← heval, Real.norm_eq_abs, sub_zero] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ((pow_le_one₀ hx.1 hx.2).trans ?_) hM0
    exact_mod_cast Nat.factorial_pos 8
  have hdeg : P.degree < (Finset.range 9).card := by
    rw [Finset.card_range]
    exact degree_sum_fin_lt _
  have h1 : P.eval 1 = ∑ i ∈ Finset.range 9,
      P.eval (node i) * (Lagrange.basis (Finset.range 9) node i).eval 1 := by
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C]
  have h2 (i : ℕ) (hi : i ∈ Finset.range 9) : |P.eval (node i)| ≤ B + M := by
    have hi8 : (i : ℝ) ≤ 8 := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hn : node i ∈ Icc 0 s0 := by
      have h3 := mul_le_mul_of_nonneg_left hi8 hs0.le
      have h4 : 0 ≤ s0 * (i : ℝ) := by positivity
      exact ⟨by simp only [hnode]; linarith, by simp only [hnode]; linarith⟩
    have h5 := abs_le.1 (hrem (node i) ⟨hn.1, hn.2.trans hs1⟩)
    have h6 := abs_le.1 (hB _ hn)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |P.eval 1| ≤ (∑ i ∈ Finset.range 9,
      |(Lagrange.basis (Finset.range 9) node i).eval 1|) * (B + M) := by
    rw [h1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (h2 i hi) (abs_nonneg _)
  have h4 := abs_le.1 (hrem 1 (right_mem_Icc.2 zero_le_one))
  linarith [(abs_le.1 h3).2]

/-- The `n`th derivative along a line is the multilinear derivative in its direction. -/
theorem line_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E → F) (c w : E) (s : ℝ) {n : ℕ}
    (h : ContDiffAt ℝ n U (c + s • w)) :
    iteratedDeriv n (fun y : ℝ => U (c + y • w)) s =
      iteratedFDeriv ℝ n U (c + s • w) (fun _ => w) := by
  set L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight w with hL
  have hLs (y : ℝ) : L y = y • w := rfl
  have h1 : (fun y : ℝ => U (c + y • w)) = (fun z => U (c + z)) ∘ L := rfl
  have h2 : ContDiffAt ℝ n (fun z => U (c + z)) (L s) := by
    rw [hLs]
    exact h.comp (s • w) (contDiff_const.add contDiff_id).contDiffAt
  rw [iteratedDeriv_eq_iteratedFDeriv, h1, DriftWard.iterated_linear_precomp L h2,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left, hLs]
  congr 1
  funext _
  rw [hLs, one_smul]

end SigmaModel.RegularNinthDerivative

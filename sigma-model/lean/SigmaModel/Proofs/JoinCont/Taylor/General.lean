module

public import SigmaModel.Proofs.Tools.Laplace.Logarithm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Taylor bounds for JoinContTaylor
General one-variable and compact-parameter estimates used for A5, B and C2
(replacing P2:L4162–4171): a symmetric second-order remainder with an explicit
constant, uniform bounds for parameter derivatives, and the remainder of
`√(q² F + η)` with a constant independent of `η`.
-/

public section

namespace SigmaModel.JoinContTaylor

open Set

private theorem segment_bound {f f' : ℝ → ℝ} {ε B : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : f 0 = 0) (hb : ∀ t ∈ Icc 0 ε, |f' t| ≤ B) (hB : 0 ≤ B) :
    ∀ t ∈ Icc 0 ε, |f t| ≤ B * ε := by
  intro t ht
  have hε : 0 ≤ ε := ht.1.trans ht.2
  have h := (convex_Icc (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) (fun s hs => (Real.norm_eq_abs _).trans_le (hb s hs))
    (left_mem_Icc.mpr hε) ht
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 hB)

/-- Symmetric second-order remainder, from a bound on the third derivative. -/
theorem symmetric_third_bound {g g₁ g₂ g₃ : ℝ → ℝ} (h₁ : ∀ t, HasDerivAt g (g₁ t) t)
    (h₂ : ∀ t, HasDerivAt g₁ (g₂ t) t) (h₃ : ∀ t, HasDerivAt g₂ (g₃ t) t)
    {ε L : ℝ} (hε : 0 ≤ ε) (hb : ∀ t ∈ Icc (-ε) ε, |g₃ t| ≤ L) :
    |g ε + g (-ε) - 2 * g 0 - ε ^ 2 * deriv (deriv g) 0| ≤ 2 * L * ε ^ 3 := by
  have hd1 : deriv g = g₁ := funext fun t => (h₁ t).deriv
  have hd2 : deriv g₁ = g₂ := funext fun t => (h₂ t).deriv
  rw [hd1, hd2]
  have hL : 0 ≤ L := (abs_nonneg _).trans (hb 0 ⟨neg_nonpos.mpr hε, hε⟩)
  have hneg {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
      HasDerivAt (fun s => f (-s)) (-f' (-t)) t := by
    have h := (hf (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h
    exact h
  have hr2 : ∀ t ∈ Icc 0 ε, |g₂ t + g₂ (-t) - 2 * g₂ 0| ≤ 2 * L * ε := by
    refine segment_bound (f := fun s => g₂ s + g₂ (-s) - 2 * g₂ 0)
      (f' := fun s => g₃ s + -g₃ (-s))
      (fun t => ((h₃ t).add (hneg h₃ t)).sub_const _) (by simp only [neg_zero]; ring)
      (fun t ht => ?_) (by linarith)
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, two_mul]
    exact add_le_add (hb t ⟨by linarith [ht.1], ht.2⟩)
      (hb (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hr1 : ∀ t ∈ Icc 0 ε, |g₁ t - g₁ (-t) - 2 * t * g₂ 0| ≤ 2 * L * ε * ε := by
    refine segment_bound (f := fun s => g₁ s - g₁ (-s) - 2 * s * g₂ 0)
      (f' := fun s => g₂ s + g₂ (-s) - 2 * g₂ 0)
      (fun t => ?_) (by simp) hr2 (by positivity)
    have h := ((h₂ t).sub (hneg h₂ t)).sub (((hasDerivAt_id t).const_mul 2).mul_const (g₂ 0))
    rw [sub_neg_eq_add, mul_one] at h
    exact h
  have hr0 : ∀ t ∈ Icc 0 ε,
      |g t + g (-t) - 2 * g 0 - t ^ 2 * g₂ 0| ≤ 2 * L * ε * ε * ε := by
    refine segment_bound (f := fun s => g s + g (-s) - 2 * g 0 - s ^ 2 * g₂ 0)
      (f' := fun s => g₁ s - g₁ (-s) - 2 * s * g₂ 0)
      (fun t => ?_) (by simp only [neg_zero]; ring) hr1 (by positivity)
    have h := (((h₁ t).add (hneg h₁ t)).sub_const (2 * g 0)).sub
      (((hasDerivAt_id t).pow 2).mul_const (g₂ 0))
    refine h.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  refine (hr0 ε ⟨hε, le_rfl⟩).trans_eq ?_
  ring

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Parameter derivatives up to the order of smoothness are uniformly bounded on
compact parameter sets and compact times. -/
theorem compact_iteratedDeriv_bound {F : P × ℝ → ℝ} {r : ℕ} (hF : ContDiff ℝ r F)
    {S : Set P} (hS : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ r, ∀ p ∈ S, ∀ t ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv j (fun w => F (p, w)) t| ≤ M := by
  have h (j : Fin (r + 1)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S, ∀ t ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv j (fun w => F (p, w)) t| ≤ M := by
    have hc := Tools.continuous_iteratedDeriv_parameter_general hF
      (j := j) (Nat.le_of_lt_succ j.isLt)
    obtain ⟨B, hB⟩ := (hS.prod (isCompact_Icc (a := (-1 : ℝ))
      (b := 1))).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun p hp t ht =>
      (hB (p, t) ⟨hp, ht⟩).trans (le_max_left _ _)⟩
  choose M hM hb using h
  refine ⟨∑ j, M j, Finset.sum_nonneg fun j _ => hM j, fun j hj p hp t ht => ?_⟩
  exact (hb ⟨j, Nat.lt_succ_of_le hj⟩ p hp t ht).trans
    (Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ _))

private theorem third_algebra {M q s Φ1 Φ2 Φ3 : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    (hqs : q ≤ 3 / 2 * s) (h1 : |Φ1| ≤ q ^ 2 * M) (h2 : |Φ2| ≤ q ^ 2 * M)
    (h3 : |Φ3| ≤ q ^ 2 * M) :
    |Φ3 / (2 * s) - 3 * Φ1 * Φ2 / (4 * s ^ 3) + 3 * Φ1 ^ 3 / (8 * s ^ 5)| ≤
      10 * (M + M ^ 2 + M ^ 3) * q := by
  rcases hq.eq_or_lt with rfl | hq0
  · have e1 : Φ1 = 0 := abs_nonpos_iff.mp (by simpa using h1)
    have e3 : Φ3 = 0 := abs_nonpos_iff.mp (by simpa using h3)
    simp [e1, e3]
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) (pow_pos hq0 2)
  set ρ := q / s with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hq hs.le
  have hρ1 : ρ ≤ 3 / 2 := (div_le_iff₀ hs).mpr hqs
  have a : |Φ3 / (2 * s)| ≤ q * (M * ρ / 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
    refine (div_le_div_of_nonneg_right h3 (by positivity)).trans_eq ?_
    rw [hρ]
    field_simp
  have b : |3 * Φ1 * Φ2 / (4 * s ^ 3)| ≤ q * (3 * M ^ 2 * ρ ^ 3 / 4) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * s ^ 3), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1
      (by norm_num)) h2 (abs_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
    rw [hρ]
    field_simp
  have c : |3 * Φ1 ^ 3 / (8 * s ^ 5)| ≤ q * (3 * M ^ 3 * ρ ^ 5 / 8) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * s ^ 5), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by norm_num)) (by positivity)).trans_eq ?_
    rw [hρ]
    field_simp
  have p3 : ρ ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ hρ0 hρ1 3
  have p5 : ρ ^ 5 ≤ (3 / 2) ^ 5 := pow_le_pow_left₀ hρ0 hρ1 5
  have hsum : M * ρ / 2 + 3 * M ^ 2 * ρ ^ 3 / 4 + 3 * M ^ 3 * ρ ^ 5 / 8 ≤
      10 * (M + M ^ 2 + M ^ 3) := by
    have x := mul_le_mul_of_nonneg_left hρ1 hM
    have y := mul_le_mul_of_nonneg_left p3 (pow_nonneg hM 2)
    have z := mul_le_mul_of_nonneg_left p5 (pow_nonneg hM 3)
    have m2 := pow_nonneg hM 2
    have m3 := pow_nonneg hM 3
    linarith
  calc
    _ ≤ |Φ3 / (2 * s)| + |3 * Φ1 * Φ2 / (4 * s ^ 3)| + |3 * Φ1 ^ 3 / (8 * s ^ 5)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ q * (M * ρ / 2) + q * (3 * M ^ 2 * ρ ^ 3 / 4) + q * (3 * M ^ 3 * ρ ^ 5 / 8) :=
      add_le_add (add_le_add a b) c
    _ = q * (M * ρ / 2 + 3 * M ^ 2 * ρ ^ 3 / 4 + 3 * M ^ 3 * ρ ^ 5 / 8) := by ring
    _ ≤ q * (10 * (M + M ^ 2 + M ^ 3)) := mul_le_mul_of_nonneg_left hsum hq
    _ = _ := by ring

/-- The symmetric remainder of `√(q² F + η)` is linear in `q`, with a constant
independent of `η`, as long as `F` stays above `1/2`. -/
theorem sqrt_symmetric_bound {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) (h0 : ∀ t, 0 ≤ F t)
    {M ε q η : ℝ} (hq : 0 ≤ q) (hη : 0 < η) (hε : 0 ≤ ε)
    (hlow : ∀ t ∈ Icc (-ε) ε, 1 / 2 ≤ F t)
    (hM : ∀ j ≤ 3, ∀ t ∈ Icc (-ε) ε, |iteratedDeriv j F t| ≤ M) :
    let g := fun t => Real.sqrt (q ^ 2 * F t + η)
    |g ε + g (-ε) - 2 * g 0 - ε ^ 2 * deriv (deriv g) 0| ≤
      20 * (M + M ^ 2 + M ^ 3) * q * ε ^ 3 := by
  intro g
  set F1 := deriv F with hF1
  set F2 := deriv F1 with hF2
  set F3 := deriv F2 with hF3
  have c1 : ContDiff ℝ 2 F1 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) F from hF)).2.2
  have c2 : ContDiff ℝ 1 F2 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) F1 from c1)).2.2
  have d0 (t : ℝ) : HasDerivAt F (F1 t) t := (hF.differentiable (by norm_num) t).hasDerivAt
  have d1 (t : ℝ) : HasDerivAt F1 (F2 t) t := (c1.differentiable (by norm_num) t).hasDerivAt
  have d2 (t : ℝ) : HasDerivAt F2 (F3 t) t := (c2.differentiable (by norm_num) t).hasDerivAt
  have hpos (t : ℝ) : 0 < q ^ 2 * F t + η :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (h0 t)) hη
  have hg (t : ℝ) : 0 < g t := Real.sqrt_pos.mpr (hpos t)
  have e0 (t : ℝ) : HasDerivAt g (q ^ 2 * F1 t / (2 * g t)) t :=
    (((d0 t).const_mul (q ^ 2)).add_const η).sqrt (hpos t).ne'
  have e1 (t : ℝ) : HasDerivAt (fun s => q ^ 2 * F1 s / (2 * g s))
      (q ^ 2 * F2 t / (2 * g t) - (q ^ 2 * F1 t) ^ 2 / (4 * g t ^ 3)) t := by
    have hn := (hg t).ne'
    refine (((d1 t).const_mul (q ^ 2)).fun_div ((e0 t).const_mul 2)
      (mul_ne_zero two_ne_zero hn)).congr_deriv ?_
    field_simp
    ring
  have e2 (t : ℝ) : HasDerivAt
      (fun s => q ^ 2 * F2 s / (2 * g s) - (q ^ 2 * F1 s) ^ 2 / (4 * g s ^ 3))
      (q ^ 2 * F3 t / (2 * g t) - 3 * (q ^ 2 * F1 t) * (q ^ 2 * F2 t) / (4 * g t ^ 3) +
        3 * (q ^ 2 * F1 t) ^ 3 / (8 * g t ^ 5)) t := by
    have hn := (hg t).ne'
    have a := ((d2 t).const_mul (q ^ 2)).fun_div ((e0 t).const_mul 2)
      (mul_ne_zero two_ne_zero hn)
    have b := (((d1 t).const_mul (q ^ 2)).fun_pow 2).fun_div (((e0 t).fun_pow 3).const_mul 4)
      (mul_ne_zero four_ne_zero (pow_ne_zero 3 hn))
    refine (a.fun_sub b).congr_deriv ?_
    push_cast
    field_simp
    ring
  have hbound : ∀ t ∈ Icc (-ε) ε,
      |q ^ 2 * F3 t / (2 * g t) - 3 * (q ^ 2 * F1 t) * (q ^ 2 * F2 t) / (4 * g t ^ 3) +
        3 * (q ^ 2 * F1 t) ^ 3 / (8 * g t ^ 5)| ≤ 10 * (M + M ^ 2 + M ^ 3) * q := by
    intro t ht
    have hd {y : ℝ} (hy : |y| ≤ M) : |q ^ 2 * y| ≤ q ^ 2 * M := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
      exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
    refine third_algebra hq (hg t) ?_
      (hd (by simpa only [iteratedDeriv_one] using hM 1 (by norm_num) t ht))
      (hd (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hM 2 (by norm_num) t ht))
      (hd (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hM 3 le_rfl t ht))
    have hs : g t ^ 2 = q ^ 2 * F t + η := Real.sq_sqrt (hpos t).le
    have hl := mul_le_mul_of_nonneg_left (hlow t ht) (sq_nonneg q)
    refine (sq_le_sq₀ hq (mul_nonneg (by norm_num) (hg t).le)).mp ?_
    rw [mul_pow, hs]
    nlinarith [mul_nonneg (sq_nonneg q) (h0 t)]
  refine (symmetric_third_bound e0 e1 e2 hε hbound).trans_eq ?_
  ring

end SigmaModel.JoinContTaylor

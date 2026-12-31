module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Abel

/-! # Bernstein approximation in the graph norm (L8186–L8191)

Vector-valued Bernstein polynomials and their first differences. -/

public section

open Set Filter Polynomial
open scoped unitInterval

namespace SigmaModel.FieldGraphTimeApprox

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weighted averaging with nonnegative Bernstein weights is a contraction. -/
theorem bernstein_sum_sub_le {n : ℕ} (x : I) (a b : Fin (n + 1) → F)
    (ε : ℝ) (h : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖(∑ i : Fin (n + 1), bernstein n i x • a i) -
      (∑ i : Fin (n + 1), bernstein n i x • b i)‖ ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ∑ i : Fin (n + 1), ‖bernstein n i x • (a i - b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (n + 1), bernstein n i x * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bernstein_nonneg]
      exact mul_le_mul_of_nonneg_left (h i) bernstein_nonneg
    _ = ε := by rw [← Finset.sum_mul, bernstein.probability, one_mul]

/-- Uniform approximation on the unit interval, in the pointwise norm. -/
theorem eventually_bernstein_le (f : C(I, F)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : I,
      ‖(∑ i : Fin (n + 1), bernstein n i x • f (bernstein.z i)) - f x‖ ≤ ε := by
  have h := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform f) ε hε
  obtain ⟨N, hN⟩ := h
  filter_upwards [eventually_ge_atTop N] with n hn x
  have hb := hN n hn
  rw [dist_eq_norm] at hb
  exact le_trans (by
    simpa [bernsteinApproximation.apply] using
      ContinuousMap.norm_coe_le_norm (bernsteinApproximation n f - f) x) hb.le

/-- Differentiation of a vector-valued Bernstein polynomial gives first differences. -/
theorem hasDerivAt_bernstein_sum (n : ℕ) (a : Fin (n + 2) → F) (x : ℝ) :
    HasDerivAt (fun t => ∑ i : Fin (n + 2), (bernsteinPolynomial ℝ (n + 1) i).eval t • a i)
      ((n + 1 : ℝ) • ∑ i : Fin (n + 1),
        (bernsteinPolynomial ℝ n i).eval x • (a i.succ - a i.castSucc)) x := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) =>
      ((bernsteinPolynomial ℝ (n + 1) (i : Fin (n + 2))).hasDerivAt x).smul_const (a i))
  apply hd.congr_deriv
  let B := fun j : ℕ => (bernsteinPolynomial ℝ n j).eval x
  have hz : B (n + 1) = 0 := by
    simp [B, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
  have hshift :
      (∑ i : Fin (n + 1), B i.val • a i.castSucc) =
        B 0 • a 0 + ∑ i : Fin (n + 1), B (i.val + 1) • a i.succ := by
    have h₁ := Fin.sum_univ_castSucc (fun i : Fin (n + 2) => B i.val • a i)
    have h₂ := Fin.sum_univ_succ (fun i : Fin (n + 2) => B i.val • a i)
    simpa [hz] using h₁.symm.trans h₂
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, bernsteinPolynomial.derivative_zero,
    bernsteinPolynomial.derivative_succ_aux, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, eval_mul, eval_neg, eval_add, eval_natCast, eval_one, eval_sub]
  change ((-(↑n + 1) : ℝ) * B 0) • a 0 +
    (∑ i : Fin (n + 1), ((↑n + 1) * (B i.val - B (i.val + 1))) • a i.succ) = _
  simp only [mul_smul, neg_smul, ← Finset.smul_sum, sub_smul, smul_sub,
    Finset.sum_sub_distrib]
  rw [hshift]
  simp only [B, smul_add]
  abel

/-- A uniform derivative estimate bounds the error of a secant slope. -/
theorem norm_secant_sub_le {f v : ℝ → F} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (v t) (Icc a b) t)
    (w : F) {ε : ℝ} (hv : ∀ t ∈ Icc a b, ‖v t - w‖ ≤ ε) :
    ‖(b - a)⁻¹ • (f b - f a) - w‖ ≤ ε := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => f s - s • w) (v t - w) (Icc a b) t := by
    simpa [Pi.sub_def] using (h t ht).sub
      (((hasDerivAt_id t).smul_const w).hasDerivWithinAt)
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hv
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  have he' : ‖f b - f a - (b - a) • w‖ ≤ ε * (b - a) := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at he
    convert he using 1
    rw [sub_smul]
    abel_nf
  have hpos := sub_pos.mpr hab
  calc
    _ = ‖(b - a)⁻¹ • (f b - f a - (b - a) • w)‖ := by
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      calc
        _ ≤ (b - a)⁻¹ * (ε * (b - a)) := mul_le_mul_of_nonneg_left he' (by positivity)
        _ = ε := by field_simp

/-- The adjacent secants converge uniformly to the derivative sampled on the coarser grid. -/
theorem eventually_bernstein_secants_le {T : ℝ} (hT : 0 < T)
    (f v : ℝ → F) (hv : ContinuousOn v (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (v t) (Icc 0 T) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (n + 1),
      ‖((n + 1 : ℝ) / T) •
        (f (T * bernstein.z i.succ) - f (T * bernstein.z i.castSucc)) -
          v (T * bernstein.z i)‖ ≤ ε := by
  obtain ⟨δ, hδ, huni⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hv)
      ε hε
  have hl : ∀ᶠ n : ℕ in atTop, T / ((n : ℝ) + 1) < δ := by
    simpa [Function.comp_def] using
      ((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1))
        |>.eventually_lt_const hδ
  filter_upwards [eventually_ge_atTop 1, hl] with n hn hs i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.is_le
  let a : ℝ := T * i.val / (n + 1)
  let b : ℝ := T * (i.val + 1 : ℝ) / (n + 1)
  let c : ℝ := T * i.val / n
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : b ≤ T := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hac : a ≤ c := by
    dsimp [a, c]
    apply (div_le_div_iff₀ (by positivity) hn').2
    nlinarith [mul_nonneg hT.le (Nat.cast_nonneg (α := ℝ) i.val)]
  have hcb : c ≤ b := by
    dsimp [b, c]
    apply (div_le_div_iff₀ hn' (by positivity)).2
    nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hi)]
  have hba : b - a = T / ((n : ℝ) + 1) := by
    dsimp [a, b]
    ring
  have hab : a < b := by
    have : 0 < b - a := hba ▸ (by positivity : 0 < T / ((n : ℝ) + 1))
    linarith
  have hc : c ∈ Icc 0 T := ⟨ha.trans hac, hcb.trans hb⟩
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) : ‖v t - v c‖ ≤ ε := by
    have hdist : dist t c < δ := by
      rw [Real.dist_eq, abs_lt]
      have hlen : b - a < δ := hba ▸ hs
      exact ⟨by linarith [ht.1, hcb], by linarith [ht.2, hac]⟩
    exact (by simpa [dist_eq_norm] using (huni t (hsub ht) c hc hdist).le)
  have hsec := norm_secant_sub_le hab
    (fun t ht => (hd t (hsub ht)).mono hsub) (v c) hdiff
  rw [hba, inv_div] at hsec
  simpa [a, b, c, bernstein.z, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    ← mul_div_assoc] using hsec

end SigmaModel.FieldGraphTimeApprox


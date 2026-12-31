module

public import Phi44Eps.Proofs.S1112.Point.Weight
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The value of a holomorphic function at zero, from its integral with the weight

Paper `paper/phi44eps.tex`, lines 4186–4191. Let `F` be holomorphic and bounded by `M` on the disc of radius `1/20 = 10σ`. On `[-σ,σ]` it differs from its Taylor polynomial of degree `n` by at most `M 2⁻ⁿ`.
So `∫ weight n t · Re F(t) dt` differs from `Re F(0)` by at most `C (1+n) M 2⁻ⁿ` (`integral_weight_sub_le`). The product `weight · Re F` is Lipschitz (`lipschitz`).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.PointRate

variable {C : ℝ} {n : ℕ}


/-- `F` is holomorphic and bounded by `M` on the disc of radius `1/20`. -/
structure IsDisc (M : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F (Metric.ball 0 (1 / 20))
  bound : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 20), ‖F z‖ ≤ M

namespace IsDisc

variable {M : ℝ} {F : ℂ → ℂ}

theorem nonneg (h : IsDisc M F) : 0 ≤ M := (norm_nonneg _).trans (h.bound 0 (by simp))

theorem comp_neg (h : IsDisc M F) : IsDisc M fun z => F (-z) :=
  ⟨h.diff.comp differentiable_neg.differentiableOn fun z hz => by simpa using hz, fun z hz => h.bound _ (by simpa using hz)⟩

private theorem mem {t : ℝ} (ht : |t| < 1 / 20) : (t : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 20) := by simpa using ht

theorem abs_re_le (h : IsDisc M F) {t : ℝ} (ht : |t| < 1 / 20) : |(F t).re| ≤ M := (Complex.abs_re_le_norm _).trans (h.bound _ (mem ht))

private theorem hasDerivAt_re (h : IsDisc M F) {t : ℝ} (ht : |t| < 1 / 20) : HasDerivAt (fun s : ℝ => (F s).re) (deriv F t).re t :=
  (h.diff.differentiableAt (Metric.isOpen_ball.mem_nhds (mem ht))).hasDerivAt.real_of_complex

private theorem abs_deriv_re_le (h : IsDisc M F) {t : ℝ} (ht : |t| ≤ 1 / 200) : |(deriv F t).re| ≤ 40 * M := by
  have hs : Metric.closedBall (t : ℂ) (1 / 40) ⊆ Metric.ball 0 (1 / 20) := by
    refine Metric.closedBall_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (t : ℂ)) (R := 1 / 40) (C := M) (f := F) (by norm_num)
    (DifferentiableOn.diffContOnCl_ball (h.diff.mono hs) subset_rfl) fun z hz => h.bound z (hs (Metric.sphere_subset_closedBall hz))
  refine (Complex.abs_re_le_norm _).trans (h1.trans (le_of_eq (by ring)))

/-- The Taylor polynomial of degree `n` (line 4190). -/
private theorem exists_taylor (h : IsDisc M F) (n : ℕ) : ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ p.eval 0 = (F 0).re ∧ ∀ t : ℝ, |t| ≤ 1 / 200 → |(F t).re - p.eval t| ≤ M * (1 / 2) ^ n := by
  have hM := h.nonneg
  let a : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0
  have hs : Metric.closedBall (0 : ℂ) (1 / 40) ⊆ Metric.ball 0 (1 / 20) := Metric.closedBall_subset_ball (by norm_num)
  have ha (k : ℕ) : ‖a k‖ ≤ M * 40 ^ k := by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 40) (C := M) (f := F) k (by norm_num)
      (DifferentiableOn.diffContOnCl_ball (h.diff.mono hs) subset_rfl) fun z hz => h.bound z (hs (Metric.sphere_subset_closedBall hz))
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc _ ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * M / (1 / 40) ^ k) := by gcongr
      _ = _ := by
        rw [one_div, inv_pow, div_inv_eq_mul]
        field_simp
  refine ⟨∑ k ∈ Finset.range (n + 1), Polynomial.C (a k).re * Polynomial.X ^ k, ?_, ?_, fun t ht => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  · rw [Polynomial.eval_finsetSum, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]
    simp [a]
  · have h1 := Complex.hasSum_taylorSeries_on_ball h.diff (z := (t : ℂ)) (mem (by linarith))
    have h2 := Complex.reCLM.hasSum h1
    have h3 (k : ℕ) : ‖(Complex.reCLM ∘ fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((t : ℂ) - 0) ^ k • iteratedDeriv k F 0) k‖ ≤ M * (1 / 5) ^ k := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have e : (k.factorial : ℂ)⁻¹ • ((t : ℂ) - 0) ^ k • iteratedDeriv k F 0 = a k * (t : ℂ) ^ k := by
        simp only [smul_eq_mul, sub_zero, a]
        ring
      rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ M * 40 ^ k * (1 / 200) ^ k := by gcongr; exact ha k
        _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
    have h4 := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num : (1 / 5 : ℝ) < 1) h3 h2 (n + 1)
    have e : ∑ k ∈ Finset.range (n + 1), (Complex.reCLM ∘ fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((t : ℂ) - 0) ^ k • iteratedDeriv k F 0) k =
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (a k).re * Polynomial.X ^ k).eval t := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e : (k.factorial : ℂ)⁻¹ • ((t : ℂ) - 0) ^ k • iteratedDeriv k F 0 = a k * ((t ^ k : ℝ) : ℂ) := by
        simp only [smul_eq_mul, sub_zero, a, Complex.ofReal_pow]
        ring
      simp only [Function.comp, e, Complex.reCLM_apply, Complex.re_mul_ofReal, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [e, norm_sub_rev, Real.norm_eq_abs, Complex.reCLM_apply] at h4
    refine h4.trans ?_
    have h5 : (1 / 5 : ℝ) ^ n ≤ (1 / 2) ^ n := by gcongr; norm_num
    calc _ = M * (1 / 5) ^ n / 4 := by rw [pow_succ]; ring
      _ ≤ M * (1 / 5) ^ n := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := by gcongr

/-- The product `weight · Re F` is Lipschitz on the whole line. -/
theorem lipschitz (h : IsDisc M F) (hw : IsWeight C n) (s t : ℝ) :
    |weight n s * (F s).re - weight n t * (F t).re| ≤ 41 * (C * (1 + n) ^ 2 * M) * |s - t| := by
  have hM := h.nonneg
  have hC := hw.one_le
  have hd (t : ℝ) : ∃ d, HasDerivAt (fun s : ℝ => weight n s * (F s).re) d t ∧ ‖d‖ ≤ 41 * (C * (1 + n) ^ 2 * M) := by
    rcases le_or_gt |t| (1 / 200) with ht | ht
    · refine ⟨_, ((hw.contDiff.differentiable (by norm_num)) t).hasDerivAt.mul (h.hasDerivAt_re (by linarith)), ?_⟩
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hw.abs_deriv_le t
      have h2 := hw.abs_le t
      have h3 := h.abs_re_le (t := t) (by linarith)
      have h4 := h.abs_deriv_re_le ht
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      calc _ ≤ C * (1 + n) ^ 2 * M + C * (1 + n) * (40 * M) := by gcongr
        _ ≤ C * (1 + n) ^ 2 * M + C * (1 + n) ^ 2 * (40 * M) := by gcongr; nlinarith
        _ = _ := by ring
    · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds (show t ∈ abs ⁻¹' Ioi (1 / 200 : ℝ) from ht)] with s hs
      rw [hw.zero s (le_of_lt hs), zero_mul]
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => weight n s * (F s).re) (C := 41 * (C * (1 + n) ^ 2 * M)) (x := t) (y := s)
    (fun x _ => (hd x).choose_spec.1.differentiableAt) (fun x _ => by rw [(hd x).choose_spec.1.deriv]; exact (hd x).choose_spec.2) (mem_univ _) (mem_univ _)
  simpa only [Real.norm_eq_abs] using this

theorem continuous_mul (h : IsDisc M F) (hw : IsWeight C n) : Continuous fun s : ℝ => weight n s * (F s).re :=
  (LipschitzWith.of_dist_le' (K := 41 * (C * (1 + n) ^ 2 * M)) fun s t => by simpa only [Real.dist_eq] using h.lipschitz hw s t).continuous

theorem integral_weight_sub_le (h : IsDisc M F) (hw : IsWeight C n) : |(∫ t : ℝ, weight n t * (F t).re) - (F 0).re| ≤ C * (1 + n) * M * (1 / 2) ^ n := by
  have hM := h.nonneg
  obtain ⟨p, h1, h2, h3⟩ := h.exists_taylor n
  have hc : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  have hz {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 1) : weight n t = 0 := hw.zero t (by
    by_contra hc
    exact ht (_root_.abs_le.1 (by linarith [not_le.1 hc])))
  have i1 : Integrable fun t : ℝ => weight n t * (F t).re := (h.continuous_mul hw).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc fun t ht => by rw [hz ht, zero_mul])
  have i2 : Integrable fun t : ℝ => weight n t * p.eval t := (show Continuous fun t : ℝ => weight n t * p.eval t from hw.continuous.mul p.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc fun t ht => by rw [hz ht, zero_mul])
  rw [← h2, ← hw.reproduce p h1]
  refine (congrArg abs (integral_sub i1 i2).symm).trans_le ?_
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ t, |weight n t| * (M * (1 / 2) ^ n) := by
        refine integral_mono (i1.sub i2).abs (hw.integrable.abs.mul_const _) fun t => ?_
        simp only
        rw [← mul_sub, abs_mul]
        rcases le_or_gt |t| (1 / 200) with ht | ht
        · exact mul_le_mul_of_nonneg_left (h3 t ht) (abs_nonneg _)
        · rw [hw.zero t ht.le]; simp
    _ = (∫ t, |weight n t|) * (M * (1 / 2) ^ n) := integral_mul_const _ _
    _ ≤ C * (1 + n) * (M * (1 / 2) ^ n) := mul_le_mul_of_nonneg_right hw.integral_abs_le (by positivity)
    _ = _ := by ring

end IsDisc

end Phi44Eps.Proofs.PointRate

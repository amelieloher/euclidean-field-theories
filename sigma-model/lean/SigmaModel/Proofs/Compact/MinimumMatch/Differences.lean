module

public import SigmaModel.Proofs.Compact.MinimumMatch.WeightedHessian
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite differences for comparing gradients, P2:L1059–1062 and L1070–1073.
-/

public section

namespace SigmaModel.CompactMinimumComparison

/-- A bound on the second derivative controls the one-sided difference error. -/
theorem first_difference_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (x v : E) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (x + t • (h • v)))
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedFDeriv ℝ 2 F (x + t • (h • v)) ![v, v]| ≤ M) :
    h * fderiv ℝ F x v ≤ F (x + h • v) - F x + M * h ^ 2 := by
  let f (t : ℝ) := F (x + t • (h • v))
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt f (h * fderiv ℝ F (x + t • (h • v)) v) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • (h • v)) (h • v) t := by
      simpa using ((hasDerivAt_id t).smul_const (h • v)).const_add x
    have hdiff := ((hs t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hline
    change HasDerivAt f ((fderiv ℝ F (x + t • (h • v))) (h • v)) t at hdiff
    rwa [map_smul, smul_eq_mul] at hdiff
  have hf : DifferentiableOn ℝ f (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, htd⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1)
    hf.continuousOn (hf.mono Set.Ioo_subset_Icc_self)
  have ht' := Set.Ioo_subset_Icc_self ht
  have hgrad : -M * h * t ≤
      fderiv ℝ F (x + t • (h • v)) v - fderiv ℝ F x v := by
    have hH' (s : ℝ) (hs' : s ∈ Set.Icc (0 : ℝ) 1) :
        -M * h * t ≤ iteratedFDeriv ℝ 2 F (x + s • ((x + t • (h • v)) - x))
          ![(x + t • (h • v)) - x, v] := by
      have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs'.1 ht'.1, (mul_le_mul hs'.2 ht'.2 ht'.1 zero_le_one).trans_eq (one_mul 1)⟩
      rw [add_sub_cancel_left, smul_smul]
      have he : iteratedFDeriv ℝ 2 F (x + (s * t) • (h • v)) ![t • (h • v), v] =
          t * h * iteratedFDeriv ℝ 2 F (x + (s * t) • (h • v)) ![v, v] := by
        simp [iteratedFDeriv_two_apply, smul_eq_mul, map_smul, smul_apply]
        ring
      rw [he]
      have hl := (abs_le.mp (hH (s * t) hst)).1
      have hmul := mul_le_mul_of_nonneg_left hl (mul_nonneg ht'.1 hh.le)
      linarith
    exact line_gradient_lower (u := x) (v := x + t • (h • v)) (p := v)
      (fun s hs' => by
        rw [add_sub_cancel_left, smul_smul]
        exact hs (s * t)
          ⟨mul_nonneg hs'.1 ht'.1,
            (mul_le_mul hs'.2 ht'.2 ht'.1 zero_le_one).trans_eq (one_mul 1)⟩) hH'
  rw [(hd t ht').deriv] at htd
  simp only [f, one_smul, zero_smul, add_zero, sub_zero, div_one] at htd
  have hmul := mul_le_mul_of_nonneg_left hgrad hh.le
  nlinarith [mul_nonneg (mul_nonneg hM (sq_nonneg h)) (sub_nonneg.mpr ht'.2)]

/-- Near-minimality under both site perturbations bounds the corresponding gradient. -/
theorem gradient_from_increments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (x v : E) {h M A : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hs : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 F (x + s • (h • v)))
    (hH : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedFDeriv ℝ 2 F (x + s • (h • v)) ![v, v]| ≤ M)
    (hplus : -A ≤ F (x + h • v) - F x) (hminus : -A ≤ F (x - h • v) - F x) :
    |fderiv ℝ F x v| ≤ A / h + M * h := by
  have hh1 :
      h * fderiv ℝ (-F) x v ≤
        -F (x + h • v) - -F x + M * h ^ 2 := by
    apply first_difference_lower _ _ _ hh hM
    · intro t ht
      exact (hs t ⟨by linarith [ht.1], ht.2⟩).neg
    · intro t ht
      rw [iteratedFDeriv_neg_apply, neg_apply, abs_neg]
      exact hH t ⟨by linarith [ht.1], ht.2⟩
  have hh2 :
      h * fderiv ℝ (-F) x (-v) ≤
        -F (x + h • (-v)) - -F x + M * h ^ 2 := by
    apply first_difference_lower _ _ _ hh hM
    · intro t ht
      rw [smul_neg, smul_neg, ← neg_smul]
      exact (hs (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg
    · intro t ht
      rw [smul_neg, smul_neg, ← neg_smul]
      rw [iteratedFDeriv_neg_apply]
      have he :
          (iteratedFDeriv ℝ 2 F (x + -t • h • v)) ![-v, -v] =
            (iteratedFDeriv ℝ 2 F (x + -t • h • v)) ![v, v] := by
        simp [iteratedFDeriv_two_apply, map_neg]
      rw [neg_apply, abs_neg, he]
      exact hH (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [fderiv_neg, neg_apply] at hh1 hh2
  rw [map_neg, neg_neg, smul_neg, ← sub_eq_add_neg] at hh2
  rw [abs_le]
  have he : (A + M * h ^ 2) / h = A / h + M * h := by field_simp
  rw [← he]
  constructor
  · have hb := (le_div_iff₀ hh).mpr (show -fderiv ℝ F x v * h ≤ A + M * h ^ 2 by
      nlinarith)
    linarith
  · exact (le_div_iff₀ hh).mpr (by nlinarith)

end SigmaModel.CompactMinimumComparison

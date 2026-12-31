module

public import Mathlib.Probability.Moments.MGFAnalytic

/-! # A log moment bound from tilted covariance (CalHistoryMGF, P2:L4758–4767) -/

public section

namespace SigmaModel.CalHistoryMGF

open MeasureTheory ProbabilityTheory

/-- A bound on the covariance with the exponential tilt gives a quadratic bound on the
centered log moment-generating function. -/
theorem log_centered_le_of_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Measurable F)
    {M K r : ℝ} (hM : ∀ x, |F x| ≤ M)
    (hcov : ∀ s : ℝ, |s| ≤ r →
      |∫ x, (F x - ∫ y, F y ∂μ) * Real.exp (s * F x) ∂μ| ≤
        K * |s| * mgf F μ s)
    {t : ℝ} (ht : |t| ≤ r) :
    Real.log (∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ) ≤ K / 2 * t ^ 2 := by
  let a := ∫ x, F x ∂μ
  have hi (s : ℝ) : Integrable (fun x => Real.exp (s * F x)) μ := by
    refine Integrable.of_bound ((hF.const_mul s).exp).aestronglyMeasurable
      (Real.exp (|s| * M)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans (abs_mul s (F x) ▸
      mul_le_mul_of_nonneg_left (hM x) (abs_nonneg s))
  have hpos (s : ℝ) : 0 < mgf F μ s := by
    rw [mgf]
    rw [integral_pos_iff_support_of_nonneg (fun _ => Real.exp_nonneg _) (hi s)]
    have hs : Function.support (fun x => Real.exp (s * F x)) = Set.univ := by
      ext x
      simp [Function.mem_support, (Real.exp_pos (s * F x)).ne']
    simp [hs]
  have hset : integrableExpSet F μ = Set.univ := Set.eq_univ_of_forall hi
  let L := fun s => Real.log (mgf F μ s) - s * a - K / 2 * s ^ 2
  have hder (s : ℝ) : HasDerivAt L
      ((∫ x, (F x - a) * Real.exp (s * F x) ∂μ) / mgf F μ s - K * s) s := by
    have hd := (hasDerivAt_mgf (X := F) (μ := μ) (t := s) (by simp [hset])).log
      (hpos s).ne'
    have hFi : Integrable (fun x => F x * Real.exp (s * F x)) μ :=
      (hi s).bdd_mul hF.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs] using hM x)
    have he : (∫ x, (F x - a) * Real.exp (s * F x) ∂μ) =
        (∫ x, F x * Real.exp (s * F x) ∂μ) - a * mgf F μ s := by
      simp_rw [sub_mul]
      rw [integral_sub hFi ((hi s).const_mul a), integral_const_mul, mgf]
    have h := (hd.sub ((hasDerivAt_id s).mul_const a)).sub
      (((hasDerivAt_id s).pow 2).const_mul (K / 2))
    convert h using 1
    · rfl
    rw [he, sub_div, mul_div_cancel_right₀ _ (hpos s).ne']
    simp only [id_eq]
    ring
  have hsmall (s : ℝ) (hs : |s| ≤ r) :
      |(∫ x, (F x - a) * Real.exp (s * F x) ∂μ) / mgf F μ s| ≤ K * |s| := by
    rw [abs_div, abs_of_pos (hpos s), div_le_iff₀ (hpos s)]
    exact hcov s hs
  have hL : L t ≤ L 0 := by
    rcases le_total 0 t with ht₀ | ht₀
    · apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s _ => (hder s).continuousAt.continuousWithinAt)
        (fun s _ => (hder s).differentiableAt.differentiableWithinAt) _ _ _ ht₀
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hder s).deriv, sub_nonpos]
        have hs' : |s| ≤ r := by
          rw [abs_of_nonneg hs.1.le]
          exact hs.2.le.trans ((le_abs_self t).trans ht)
        have h := (le_abs_self _).trans (hsmall s hs')
        rwa [abs_of_nonneg hs.1.le] at h
      · exact ⟨le_rfl, ht₀⟩
      · exact ⟨ht₀, le_rfl⟩
    · apply monotoneOn_of_deriv_nonneg (convex_Icc t 0)
        (fun s _ => (hder s).continuousAt.continuousWithinAt)
        (fun s _ => (hder s).differentiableAt.differentiableWithinAt) _ _ _ ht₀
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hder s).deriv, sub_nonneg]
        have hs' : |s| ≤ r := by
          rw [abs_of_nonpos hs.2.le]
          exact (neg_le_neg hs.1.le).trans ((neg_le_abs t).trans ht)
        have h := (neg_le_abs _).trans (hsmall s hs')
        rw [abs_of_nonpos hs.2.le, mul_neg] at h
        linarith
      · exact ⟨le_rfl, ht₀⟩
      · exact ⟨ht₀, le_rfl⟩
  have he : (∫ x, Real.exp (t * (F x - a)) ∂μ) = mgf F μ t * Real.exp (-(t * a)) := by
    simp_rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    rw [integral_mul_const, mgf]
  change Real.log (∫ x, Real.exp (t * (F x - a)) ∂μ) ≤ _
  rw [he, Real.log_mul (hpos t).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hzero : L 0 = 0 := by simp [L, mgf]
  change Real.log (mgf F μ t) - t * a - K / 2 * t ^ 2 ≤ L 0 at hL
  linarith

end SigmaModel.CalHistoryMGF

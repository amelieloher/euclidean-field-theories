module

public import SigmaModel.Proofs.Bg.Paths.Completion.Orthogonality
public import SigmaModel.Proofs.Bg.Paths.Completion.RowMeasure

/-!
# Squared coupling cost for GaussCompletion

Orthogonality and the matrix comparison of L8226–L8234 on one mesh row.
-/

public section

open Filter Matrix MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.Bg.GaussCompletion.MeshRow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d N : ℕ} (R : MeshRow P d N)

private noncomputable def difference (a : ℝ) (k : Fin N) (o : Ω) : Amb d :=
  R.step k o - R.changed a k o

omit [IsProbabilityMeasure P] in
private lemma difference_eq (a : ℝ) (k : Fin N) (o : Ω) :
    R.difference a k o = applyCov (1 - R.transform a k o) (R.step k o) := by
  simp only [difference, changed, applyCov, map_sub, map_one, _root_.sub_apply,
    one_apply_eq_self]

private lemma difference_memLp {a : ℝ} (ha : 0 < a) (k : Fin N) :
    MemLp (R.difference a k) 2 P :=
  ((R.step_memLp k).sub (R.changed_memLp ha k)).mono_exponent (by norm_num)

private lemma difference_centered {a : ℝ} (ha : 0 < a) (k : Fin N) (i : Fin d) :
    condExp (R.filtration k.val) P (fun o => R.difference a k o i) =ᵐ[P] 0 := by
  have hS := coordinate_memLp ((R.step_memLp k).mono_exponent (by norm_num :
    (2 : ℝ≥0∞) ≤ 4)) i
  have hT := coordinate_memLp ((R.changed_memLp ha k).mono_exponent (by norm_num :
    (2 : ℝ≥0∞) ≤ 4)) i
  have h := condExp_sub (hS.integrable (by norm_num)) (hT.integrable (by norm_num))
    (R.filtration k.val)
  filter_upwards [h, R.centered k i, R.changed_centered ha k i] with o ho h₁ h₂
  change condExp _ P ((fun o => R.step k o i) - (fun o => R.changed a k o i)) o = _
  rw [ho, Pi.sub_apply, h₁, h₂, Pi.zero_apply, sub_zero]

private lemma difference_cov {a : ℝ} (ha : 0 < a) (k : Fin N) :
    conditionalCovariance (R.filtration k.val) P (R.difference a k) =ᵐ[P]
      fun o => (1 - R.transform a k o) * R.source k o * (1 - R.transform a k o)ᵀ := by
  have hM : @Measurable Ω (Cov d) (R.filtration k.val) _
      (fun o => 1 - R.transform a k o) := by
    have hh : Measurable (fun T : Cov d => 1 - T) := by
      refine Matrix.measurable_iff.mpr fun i j => ?_
      simp only [Matrix.sub_apply]
      exact measurable_const.sub Matrix.measurable_apply
    exact hh.comp (R.transform_measurable a k)
  have hB (o : Ω) (i j : Fin d) :
      ‖(1 - R.transform a k o) i j‖ ≤ 1 + Real.sqrt (R.cap / a) := by
    have hOne : ‖(1 : Cov d) i j‖ ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    exact (norm_sub_le _ _).trans (add_le_add hOne (R.transform_entry_bound ha k o i j))
  have h := conditional_apply_cov (R.filtration.le k.val) hM hB
    (by positivity) ((R.step_memLp k).mono_exponent (by norm_num))
  rw [show R.difference a k = _ from funext (R.difference_eq a k)]
  filter_upwards [h, R.source_ae k] with o ho hs
  rw [ho, hs]

private lemma trace_residual_integrable {a : ℝ} (ha : 0 < a) (k : Fin N) :
    Integrable (fun o => (R.residual a k o).trace) P := by
  have hm : Measurable (R.residual a k) :=
    (R.residual_measurable a k).mono (R.filtration.le _) le_rfl
  have ht : Measurable (fun o => (R.residual a k o).trace) :=
    Finset.measurable_fun_sum _ fun _ _ => hm.eval_matrix
  refine Integrable.of_bound ht.aestronglyMeasurable R.cap (ae_of_all _ fun o => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (R.residual_psd ha.le k o).trace_nonneg]
  have h := (R.changed_cov_psd ha k o).trace_nonneg
  rw [Matrix.trace_sub] at h
  exact (sub_nonneg.mp h).trans (R.target_trace k o)

omit [IsProbabilityMeasure P] in
private lemma trace_error_nonneg (a : ℝ) (k : Fin N) (o : Ω) :
    0 ≤ ((1 - R.transform a k o) * R.source k o * (1 - R.transform a k o)ᵀ).trace := by
  have h := (R.source_psd k o).mul_mul_conjTranspose_same (1 - R.transform a k o)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.trace_nonneg

lemma law_cost_bound (hPS : PowersStormer.Stmt) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    {E : Ω → Amb n} (hE : Measurable E) :
    (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2 ∂(R.law a hE : Measure (Amb n × Amb d × Amb d))) ≤
      ENNReal.ofReal ((1 + ε) * Real.sqrt d) *
        (∑ k, ∫⁻ o, ENNReal.ofReal (completionHS (R.source k o - R.target k o)) ∂P) +
      ENNReal.ofReal ((1 + ε) * Real.sqrt d * (a * Real.sqrt d) * N +
        (1 + ε⁻¹) * a * d * N) := by
  let T := R.transform a
  let C (k : Fin N) (o : Ω) := ((1 - T k o) * R.source k o * (1 - T k o)ᵀ).trace
  let J (k : Fin N) (o : Ω) := (R.residual a k o).trace
  let H (k : Fin N) (o : Ω) := completionHS (R.source k o - R.target k o)
  let c := (1 + ε) * Real.sqrt d
  let b := c * (a * Real.sqrt d) + (1 + ε⁻¹) * a * d
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hCJ (k : Fin N) (o : Ω) : 0 ≤ C k o + J k o :=
    add_nonneg (R.trace_error_nonneg a k o) (R.residual_psd ha.le k o).trace_nonneg
  have hY (k : Fin N) : @Measurable Ω (Amb d) (R.filtration (k.val + 1)) _
      (R.difference a k) ∧ MemLp (R.difference a k) 2 P :=
    ⟨(R.step_measurable k).sub (R.changed_measurable a k), R.difference_memLp ha k⟩
  have hsum := integral_norm_sum_sq R.filtration (R.difference a) hY (R.difference_centered ha)
  have hsumLp : MemLp (fun o => ∑ k, R.difference a k o) 2 P :=
    memLp_finsetSum (s := Finset.univ) (fun k _ => R.difference_memLp ha k)
  have hInt := hsumLp.integrable_norm_pow' (p := 2)
  have hCov k := integral_norm_sq_of_condCov (R.filtration.le k.val)
    (R.difference_memLp ha k) (R.difference_cov ha k)
  have hJ (k : Fin N) : Integrable (J k) P := R.trace_residual_integrable ha k
  have hnoiseInt : Integrable (fun o => (R.noiseCov a o).trace) P := by
    simp only [noiseCov, Matrix.trace_sum]
    exact integrable_finsetSum _ fun k _ => hJ k
  have hcost :
      (∫ o, ‖∑ k, R.difference a k o‖ ^ 2 + (R.noiseCov a o).trace ∂P) =
        ∑ k, ∫ o, C k o + J k o ∂P := by
    rw [integral_add hInt hnoiseInt, hsum]
    simp only [noiseCov, Matrix.trace_sum]
    rw [integral_finsetSum _ (fun k _ => hJ k), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hCov k).2, integral_add (hCov k).1 (hJ k)]
  have hCH (k : Fin N) (o : Ω) : C k o + J k o ≤ c * H k o + b := by
    have h := recolor_cost_bound hPS (R.source_psd k o) (R.target_psd k o) ha hε
    exact h.trans_eq (by dsimp only [c, b, H]; ring)
  rw [R.law_cost_eq ha.le hE]
  change (∫⁻ o, ENNReal.ofReal (‖∑ k, R.difference a k o‖ ^ 2 +
    (R.noiseCov a o).trace) ∂P) ≤ _
  have hsumInt : Integrable (fun o => ‖∑ k, R.difference a k o‖ ^ 2 +
      (R.noiseCov a o).trace) P := hInt.add hnoiseInt
  rw [← ofReal_integral_eq_lintegral_ofReal hsumInt
    (ae_of_all _ fun o => add_nonneg (sq_nonneg _) (R.noiseCov_psd ha.le o).trace_nonneg), hcost]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => integral_nonneg (hCJ k))]
  have hterm (k : Fin N) :
      ENNReal.ofReal (∫ o, C k o + J k o ∂P) ≤
        ENNReal.ofReal c * (∫⁻ o, ENNReal.ofReal (H k o) ∂P) + ENNReal.ofReal b := by
    have hA : Measurable (R.source k) :=
      (R.source_measurable k).mono (R.filtration.le _) le_rfl
    have hB : Measurable (R.target k) :=
      (R.target_measurable k).mono (R.filtration.le _) le_rfl
    have hH : Measurable (H k) := by
      simp only [H, completionHS, Matrix.sub_apply]
      exact Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun i _ =>
        Finset.measurable_fun_sum _ fun j _ =>
          ((hA.eval_matrix (i := i) (j := j)).sub hB.eval_matrix).pow_const 2)
    have hH₀ (o : Ω) : 0 ≤ H k o := Real.sqrt_nonneg _
    have hi : Integrable (fun o => C k o + J k o) P := (hCov k).1.add (hJ k)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hCJ k))]
    refine (lintegral_mono fun o => ENNReal.ofReal_le_ofReal (hCH k o)).trans_eq ?_
    simp_rw [ENNReal.ofReal_add (mul_nonneg hc (hH₀ _)) hb, ENNReal.ofReal_mul hc]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hH.ennreal_ofReal,
      lintegral_const, measure_univ, mul_one]
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 2
  dsimp only [b, c]
  ring

end SigmaModel.Bg.GaussCompletion.MeshRow

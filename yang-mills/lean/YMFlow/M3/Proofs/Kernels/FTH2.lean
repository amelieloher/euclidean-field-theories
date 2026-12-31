module

public import YMFlow.M3.Proofs.Kernels.FTH1

/-!
# l.kernels, helper: integrability of the pieces of the cut-off radial transforms
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Real

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

lemma integrable_mul_bdd {f g : (Dir → ℝ) → ℂ} (hg : Integrable g) (hf : Continuous f)
    (hb : ∀ k, ‖f k‖ ≤ 1) : Integrable fun k => f k * g k :=
  hg.norm.mono' (hf.aestronglyMeasurable.mul hg.1) (ae_of_all _ fun k => by
    rw [norm_mul]; nlinarith [norm_nonneg (g k), hb k])

lemma Rapid.integrable {φ : (Dir → ℝ) → ℂ} (h : Rapid φ) : Integrable φ := by
  have := h.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
  exact (integrable_norm_iff h.1.continuous.aestronglyMeasurable).1 this

lemma Rapid.integrable_mul_ek {φ : (Dir → ℝ) → ℂ} (h : Rapid φ) (d : Dir → ℝ) :
    Integrable fun k => φ k * ek d k := by
  have := integrable_mul_bdd h.integrable (continuous_ek d) fun k => (norm_ek d k).le
  simpa only [mul_comm] using this

lemma integral_eq_fourierExt (χ : ℝ → ℝ) {a : ℕ} (ha : a < 4) (f : (Dir → ℝ) → ℂ) (x : Dir → ℝ) :
    ∫ k, f k * ek x k = ((2 * π) ^ 4 : ℝ) • M3.Extension.fourierExt χ a f x := by
  rw [M3.Extension.fourierExt, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  congr 1; funext k
  simp [M3.Extension.extIntegrand, ek, show ¬ 4 ≤ a by omega]

lemma integrable_ext_mul {χ : ℝ → ℝ} {a : ℕ} (ha : a < 4) {f : (Dir → ℝ) → ℂ}
    (h : ∀ x, Integrable (M3.Extension.extIntegrand χ a f x)) (x : Dir → ℝ) :
    Integrable fun k => f k * ek x k :=
  (h x).congr (ae_of_all _ fun k => by simp [M3.Extension.extIntegrand, ek, show ¬ 4 ≤ a by omega])

lemma integrable_gs1 (d : Dir → ℝ) :
    Integrable fun k => ((Real.exp (-esq k) * (esq k)⁻¹ : ℝ) : ℂ) * ek d k := by
  refine (integrable_schw1 d).integral_prod_left.congr ?_
  filter_upwards [Measure.ae_ne volume (0 : Dir → ℝ)] with k hk
  rw [integral_mul_const, integral_complex_ofReal, schwinger1 (Lib.Misc.esq_pos hk)]

lemma integrable_gs2 (d : Dir → ℝ) :
    Integrable fun k => ((Real.exp (-esq k) * ((esq k) ^ 2)⁻¹ : ℝ) : ℂ) * (ek d k - 1) := by
  refine (integrable_schw2 d).integral_prod_left.congr ?_
  filter_upwards [Measure.ae_ne volume (0 : Dir → ℝ)] with k hk
  rw [integral_mul_const, integral_complex_ofReal, schwinger2 (Lib.Misc.esq_pos hk)]

lemma continuous_chiTC {χ : ℝ → ℝ} (hχ : IsCutoff χ) : Continuous fun k => (chiT χ k : ℂ) :=
  Complex.continuous_ofReal.comp (contDiff_chiT hχ).continuous

lemma norm_chiTC_le {χ : ℝ → ℝ} (hχ : IsCutoff χ) (k : Dir → ℝ) : ‖(chiT χ k : ℂ)‖ ≤ 1 :=
  norm_chiT_le hχ k

end YMFlow.M3.Proofs.Kernels

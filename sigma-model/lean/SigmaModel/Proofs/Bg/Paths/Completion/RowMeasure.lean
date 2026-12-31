module

public import SigmaModel.Proofs.Bg.Paths.Completion.Gaussian
public import SigmaModel.Proofs.Bg.Paths.Completion.Limit
public import SigmaModel.Proofs.Bg.Paths.Completion.Row

/-!
# Probability measures of regularized rows for GaussCompletion

The discrete terminal coupling corresponding to L8224–L8236.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace SigmaModel.Bg.GaussCompletion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d N : ℕ}

lemma normal_char_prod {E : Ω → Amb n} {Y : Ω → Amb d} {C : Ω → Cov d}
    (hE : Measurable E) (hY : Measurable Y) (hC : Measurable C)
    (hC₀ : ∀ o, (C o).PosSemidef) (ξ : Amb d) {φ : Amb n → ℂ}
    (hφ : Measurable φ) {M : ℝ} (hM : ∀ e, ‖φ e‖ ≤ M) :
    (∫ p : Ω × Amb d, φ (E p.1) *
        Complex.exp (Complex.I * (inner ℝ ξ (Y p.1 + normalNoise (C p.1) p.2) : ℂ))
        ∂(P.prod (stdGaussian (Amb d)))) =
      ∫ o, φ (E o) * dampedChar (inner ℝ ξ (Y o)) (inner ℝ ξ (applyCov (C o) ξ)) ∂P := by
  let f (p : Ω × Amb d) := φ (E p.1) *
    Complex.exp (Complex.I * (inner ℝ ξ (Y p.1 + normalNoise (C p.1) p.2) : ℂ))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hi : Integrable f (P.prod (stdGaussian (Amb d))) := by
    refine Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun p => ?_)
    dsimp only [f]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hM _
  rw [integral_prod f hi]
  apply integral_congr_ae
  exact ae_of_all _ fun o => by
    dsimp only [f]
    rw [integral_const_mul, integral_normalNoise_char _ ξ (hC₀ o)]

/-- Joint law of the initial variable and the conditionally Gaussian target. -/
noncomputable def gaussianJoint (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Ω → Amb n} (hE : Measurable E) {C : Ω → Cov d} (hC : Measurable C) :
    ProbabilityMeasure (Amb n × Amb d) :=
  probabilityLaw (P.prod (stdGaussian (Amb d)))
    ((hE.comp measurable_fst).prodMk
      (measurable_normalNoise.comp ((hC.comp measurable_fst).prodMk measurable_snd))).aemeasurable

lemma gaussianJoint_char {E : Ω → Amb n} {C : Ω → Cov d} (hE : Measurable E)
    (hC : Measurable C) (hC₀ : ∀ o, (C o).PosSemidef)
    (ξ : Amb d) {φ : Amb n → ℂ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ e, ‖φ e‖ ≤ M) :
    (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))
        ∂(gaussianJoint P hE hC : Measure (Amb n × Amb d))) =
      ∫ o, φ (E o) * gaussianChar (inner ℝ ξ (applyCov (C o) ξ)) ∂P := by
  have hg : Measurable (fun z : Amb n × Amb d =>
      φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))) :=
    (hφ.comp measurable_fst).mul (by fun_prop)
  rw [gaussianJoint, probabilityLaw_coe, integral_map (by fun_prop) hg.aestronglyMeasurable]
  simpa only [Function.comp_apply, zero_add, inner_zero_right, dampedChar, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one] using
    normal_char_prod (P := P) hE (Y := fun _ => 0) measurable_const hC hC₀ ξ hφ hM

namespace MeshRow

variable (R : MeshRow P d N)

/-- Covariance of the total Gaussian correction in a regularized row. -/
noncomputable def noiseCov (a : ℝ) (o : Ω) : Cov d := ∑ k, R.residual a k o

omit [IsProbabilityMeasure P] in
lemma noiseCov_measurable (a : ℝ) : Measurable (R.noiseCov a) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  simp only [noiseCov, Matrix.sum_apply]
  exact Finset.measurable_fun_sum _ fun k _ =>
    ((R.residual_measurable a k).mono (R.filtration.le _) le_rfl).eval_matrix

omit [IsProbabilityMeasure P] in
lemma noiseCov_psd {a : ℝ} (ha : 0 ≤ a) (o : Ω) : (R.noiseCov a o).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ => R.residual_psd ha k o

/-- Full sampled triple for one row of the coupling. -/
noncomputable def sample (a : ℝ) (E : Ω → Amb n) (p : Ω × Amb d) : Amb n × Amb d × Amb d :=
  (E p.1, ∑ k, R.step k p.1, (∑ k, R.changed a k p.1) + normalNoise (R.noiseCov a p.1) p.2)

omit [IsProbabilityMeasure P] in
lemma sample_measurable (a : ℝ) {E : Ω → Amb n} (hE : Measurable E) :
    Measurable (R.sample a E) := by
  have hs (k : Fin N) : Measurable (R.step k) :=
    (R.step_measurable k).mono (R.filtration.le _) le_rfl
  have hc (k : Fin N) : Measurable (R.changed a k) :=
    (R.changed_measurable a k).mono (R.filtration.le _) le_rfl
  have hn := R.noiseCov_measurable a
  unfold sample
  fun_prop

/-- Joint distribution of the row sums with one instance of the initial variable. -/
noncomputable def law (a : ℝ) {E : Ω → Amb n} (hE : Measurable E) :
    ProbabilityMeasure (Amb n × Amb d × Amb d) :=
  probabilityLaw (P.prod (stdGaussian (Amb d))) (R.sample_measurable a hE).aemeasurable

lemma law_source (a : ℝ) {E : Ω → Amb n} (hE : Measurable E) :
    (R.law a hE : Measure (Amb n × Amb d × Amb d)).map (fun z => (z.1, z.2.1)) =
      P.map (fun o => (E o, ∑ k, R.step k o)) := by
  have hstep (k : Fin N) : Measurable (R.step k) :=
    (R.step_measurable k).mono (R.filtration.le _) le_rfl
  rw [law, probabilityLaw_coe, Measure.map_map (by fun_prop) (R.sample_measurable a hE)]
  change (P.prod (stdGaussian (Amb d))).map ((fun o => (E o, ∑ k, R.step k o)) ∘ Prod.fst) = _
  rw [← Measure.map_map (by fun_prop) measurable_fst, measurePreserving_fst.map_eq]

lemma law_char {a : ℝ} (ha : 0 ≤ a) {E : Ω → Amb n} (hE : Measurable E)
    (ξ : Amb d) {φ : Amb n → ℂ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ e, ‖φ e‖ ≤ M) :
    (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2.2 : ℂ))
        ∂(R.law a hE : Measure (Amb n × Amb d × Amb d))) =
      ∫ o, φ (E o) * dampedChar (inner ℝ ξ (∑ k, R.changed a k o))
        (inner ℝ ξ (applyCov (R.noiseCov a o) ξ)) ∂P := by
  have hY : Measurable (fun o => ∑ k, R.changed a k o) :=
    Finset.measurable_fun_sum _ fun k _ => (R.changed_measurable a k).mono
      (R.filtration.le _) le_rfl
  have hg : Measurable (fun z : Amb n × Amb d × Amb d =>
      φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2.2 : ℂ))) :=
    (hφ.comp measurable_fst).mul (by fun_prop)
  rw [law, probabilityLaw_coe, integral_map (R.sample_measurable a hE).aemeasurable
    hg.aestronglyMeasurable]
  exact normal_char_prod hE hY (R.noiseCov_measurable a) (R.noiseCov_psd ha) ξ hφ hM

lemma law_cost_eq {a : ℝ} (ha : 0 ≤ a) {E : Ω → Amb n} (hE : Measurable E) :
    (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2 ∂(R.law a hE : Measure (Amb n × Amb d × Amb d))) =
      ∫⁻ o, ENNReal.ofReal
        (‖∑ k, (R.step k o - R.changed a k o)‖ ^ 2 + (R.noiseCov a o).trace) ∂P := by
  have hs : Measurable (R.sample a E) := R.sample_measurable a hE
  have hg : Measurable (fun z : Amb n × Amb d × Amb d => ‖z.2.1 - z.2.2‖ₑ ^ 2) := by fun_prop
  have hg' : AEMeasurable (fun p => ‖(R.sample a E p).2.1 - (R.sample a E p).2.2‖ₑ ^ 2)
      (P.prod (stdGaussian (Amb d))) := (hg.comp hs).aemeasurable
  rw [law, probabilityLaw_coe, lintegral_map hg hs, lintegral_prod _ hg']
  apply lintegral_congr
  intro o
  simp only [sample, ← sub_sub, ← Finset.sum_sub_distrib]
  exact lintegral_normalNoise_sq _ (R.noiseCov_psd ha o)

end MeshRow

end SigmaModel.Bg.GaussCompletion

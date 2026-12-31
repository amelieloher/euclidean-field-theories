module

public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Invariant exterior weighting
The change of law at L6163.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.ScreenBad

theorem withDensity_bind_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (κ : Kernel Ω Ω) [IsMarkovKernel κ]
    (hμ : κ ∘ₘ μ = μ) {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hlocal : ∀ x, ∀ᵐ y ∂κ x, f y = f x) :
    κ ∘ₘ (μ.withDensity f) = μ.withDensity f := by
  ext s hs
  calc
    (κ ∘ₘ μ.withDensity f) s = ∫⁻ x, f x * κ x s ∂μ := by
      rw [Measure.bind_apply hs κ.measurable.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul μ hf (κ.measurable_coe hs)]
      rfl
    _ = ((κ.withDensity (fun _ y => f y)) ∘ₘ μ) s := by
      rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
      apply lintegral_congr
      intro x
      rw [Kernel.withDensity_apply _ (by fun_prop), withDensity_apply _ hs]
      rw [← Measure.restrict_apply_univ s, ← lintegral_const]
      exact (lintegral_congr_ae (ae_restrict_of_ae (hlocal x))).symm
    _ = μ.withDensity f s := by rw [← Measure.withDensity_comp hf, hμ]

open Bg

/-- Nonnegative bounded tests are integrable under any finite measure. -/
theorem integrable_nonneg_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Measurable F)
    {M : ℝ} (hb : ∀ x, 0 ≤ F x ∧ F x ≤ M) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable M
    (.of_forall fun x => by simpa [Real.norm_of_nonneg (hb x).1] using (hb x).2)

/-- The normalized exterior weight is again invariant under the Gibbs update. -/
theorem exterior_tilt {n t w : ℕ} (hn : 0 < n) {β : ℝ} (X : Finset (Site t w))
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) {F : Config (Site t w) n → ℝ}
    (hF : Measurable F) (hF₀ : ∀ q, 0 ≤ F q)
    (hExt : ∀ q q', Set.EqOn q q' (↑X : Set (Site t w))ᶜ → F q = F q')
    (hi : Integrable F μ) (hm : 0 < ∫ q, F q ∂μ) :
    let ν := μ.withDensity fun q => ENNReal.ofReal (F q / ∫ q, F q ∂μ)
    IsProbabilityMeasure ν ∧ ν.bind (condUpdate β X) = ν ∧
      ∀ G : Config (Site t w) n → ℝ,
        (∫ q, F q * G q ∂μ) = (∫ q, F q ∂μ) * ∫ q, G q ∂ν := by
  dsimp only
  let m := ∫ q, F q ∂μ
  let f (q : Config (Site t w) n) := Real.toNNReal (F q / m)
  have hf : Measurable f := (hF.div_const m).real_toNNReal
  have hcoe (q) : (f q : ℝ) = F q / m :=
    Real.coe_toNNReal _ (div_nonneg (hF₀ q) hm.le)
  let ν := μ.withDensity fun q => (f q : ℝ≥0∞)
  change IsProbabilityMeasure ν ∧ ν.bind (condUpdate β X) = ν ∧
    ∀ G : Config (Site t w) n → ℝ, (∫ q, F q * G q ∂μ) = m * ∫ q, G q ∂ν
  have hnorm : ∀ G : Config (Site t w) n → ℝ,
      (∫ q, G q ∂ν) = (∫ q, F q * G q ∂μ) / m := by
    intro G
    rw [show ν = μ.withDensity (fun q => (f q : ℝ≥0∞)) from rfl,
      integral_withDensity_eq_integral_smul hf]
    simp only [NNReal.smul_def, hcoe, smul_eq_mul]
    rw [← integral_div]
    congr 1
    funext q
    ring
  have hprob : IsProbabilityMeasure ν := by
    constructor
    change μ.withDensity (fun q => (f q : ℝ≥0∞)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ q, ENNReal.ofReal (F q / m) ∂μ) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const m)
      (.of_forall fun q => div_nonneg (hF₀ q) hm.le), integral_div]
    change ENNReal.ofReal (m / m) = 1
    simp [show m ≠ 0 from hm.ne']
  refine ⟨hprob, ?_, fun G => ?_⟩
  · obtain ⟨κ, hκ, hk⟩ := CondUpdateKernel.proof n t w hn β X
    have hke : (κ : Config (Site t w) n → Measure (Config (Site t w) n)) =
        condUpdate β X := funext hk
    have hcomp : κ ∘ₘ μ = μ := by
      rw [hke, hμ]
    have hl (q : Config (Site t w) n) :
        ∀ᵐ r ∂κ q, (f r : ℝ≥0∞) = f q := by
      rw [hk, condUpdate, ae_map_iff (continuous_glue X q).measurable.aemeasurable]
      swap
      · exact measurableSet_eq_fun hf.coe_nnreal_ennreal measurable_const
      exact .of_forall fun p => by
        have he := hExt (glue X p q) q (fun x hx => by
          change x ∉ X at hx
          simp [glue, hx])
        simp [f, he]
    rw [← hke]
    exact withDensity_bind_eq μ κ hcomp hf.coe_nnreal_ennreal hl
  · rw [hnorm]
    field_simp [show m ≠ 0 from hm.ne']

end SigmaModel.ScreenBad

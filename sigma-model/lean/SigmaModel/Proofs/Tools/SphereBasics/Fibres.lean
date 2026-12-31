module

public import SigmaModel.Defs.Screen.Box
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
Integration over conditional laws on finite products of spheres (L5531–L5541, L5869–L5886).
Use the weighted Fubini formula with an invariant law and a globally integrable weighted
test; compactness also supplies integrability on individual fibres for continuous tests.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.Tools

open Bg

variable {n t w : ℕ}

/-- A uniformly bounded nonnegative density gives a finite conditional measure. -/
theorem screenWeightedLaw_finite (hn : 0 < n) {β M : ℝ} (X : Finset (Site t w))
    (η : Config (Site t w) n) (W : Config (Site t w) n → ℝ) (hW : ∀ q, W q ≤ M) :
    IsFiniteMeasure (screenWeightedLaw β X η W) := by
  let := isProbabilityMeasure_condLaw hn β X η
  constructor
  rw [screenWeightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hW (glue X q η)))).trans_lt
    (by simp : (∫⁻ _ : Config X n, ENNReal.ofReal M ∂condLaw β X η) < ⊤)

/-- Continuous tests are integrable on a finite product of spheres for any finite measure. -/
theorem integrable_continuous_config {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν] {F : Config ι n → E}
    (hF : Continuous F) : Integrable F ν := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable B (.of_forall fun q => hB q (Set.mem_univ q))

/-- The weighted fibre integral is an ordinary conditional integral of the weighted test. -/
theorem integral_weighted_fibre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {β : ℝ} (X : Finset (Site t w)) (η : Config (Site t w) n)
    (W : Config (Site t w) n → ℝ) (hW : Measurable W) (hW₀ : ∀ q, 0 ≤ W q)
    (F : Config X n → E) :
    (∫ q, F q ∂screenWeightedLaw β X η W) =
      ∫ q, W (glue X q η) • F q ∂condLaw β X η := by
  let f : Config X n → ℝ≥0 := fun q => Real.toNNReal (W (glue X q η))
  change (∫ q, F q ∂(condLaw β X η).withDensity (fun q => (f q : ℝ≥0∞))) = _
  have hf : Measurable f := (hW.comp (continuous_glue X η).measurable).real_toNNReal
  refine (integral_withDensity_eq_integral_smul (μ := condLaw β X η) hf _).trans ?_
  exact integral_congr_ae (.of_forall fun q => by
    simp [NNReal.smul_def, f, Real.coe_toNNReal _ (hW₀ (glue X q η))])

/-- A measurable weight on glued configurations gives an s-finite kernel on the fibre. -/
theorem screenWeightedLaw_kernel (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (W : Config (Site t w) n → ℝ) (hW : Measurable W) :
    ∃ κ : Kernel (Config (Site t w) n) (Config X n), IsSFiniteKernel κ ∧
      ∀ η, κ η = screenWeightedLaw β X η W := by
  obtain ⟨κ, hκ, hκ_apply⟩ := CondLawKernel.proof n t w hn β X
  have h_ext : Measurable (exterior X : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (exterior X) h_ext
  let density (η : Config (Site t w) n) (q : Config X n) :=
    ENNReal.ofReal (W (glue X q η))
  have hd : Measurable (Function.uncurry density) :=
    (hW.comp (LawKernel.continuous_glue_joint X).measurable).ennreal_ofReal
  refine ⟨κ'.withDensity density, Kernel.IsSFiniteKernel.withDensity κ'
    (fun _ _ => ENNReal.ofReal_ne_top), fun η => ?_⟩
  rw [Kernel.withDensity_apply _ hd, Kernel.comap_apply, hκ_apply]
  rfl

end SigmaModel.Tools

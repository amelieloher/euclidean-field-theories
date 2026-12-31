module

public import SigmaModel.Proofs.Mob.TrialGradient.Conditional

/-! Conditional Jensen for the complex pairing in L5555–L5559. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialPairing

/-- A full-law error in a conditional integral has an exterior measurable
majorant with the same moment bound. -/
theorem conditional_norm_error {R n : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site R R)) {p C : ℝ} (hp : 1 ≤ p)
    (f g : Config (Site R R) n → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ Kf, ∀ q, ‖f q‖ ≤ Kf) (hgb : ∃ Kg, ∀ q, ‖g q‖ ≤ Kg)
    (hgext : ∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → g η = g η')
    (hm : eLpNorm (f-g) (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C) :
    MobExteriorBound (n := n) β Q p C
      (fun η E => ‖(∫ q, f (glue Q q η) ∂condLaw β Q η) - g η‖ ≤ E) := by
  obtain ⟨Kf, hKf⟩ := hfb
  obtain ⟨Kg, hKg⟩ := hgb
  let F (q : Config (Site R R) n) := ‖f q - g q‖
  have hF : Measurable F := (hf.sub hg).norm
  have hFb (q : Config (Site R R) n) : ‖F q‖ ≤ Kf+Kg := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hKf q) (hKg q))
  have hc := CostTraceLow.conditional_moment hn β Q p hp F hF ⟨Kf+Kg, hFb⟩
  let E (η : Config (Site R R) n) := ∫ q, F (glue Q q η) ∂condLaw β Q η
  refine ⟨E, hc.1, ?_, ?_, ?_⟩
  · intro η η' hη
    have hlaw : condLaw β Q η = condLaw β Q η' := by
      apply Bg.CondLawLocality.proof
      intro x hx
      exact hη hx.1
    unfold E
    rw [hlaw]
    congr 1
    funext q
    have hglue : glue Q q η = glue Q q η' := by
      funext x
      by_cases hx : x ∈ Q
      · simp [glue, hx]
      · simp only [glue, hx]
        exact hη hx
    rw [hglue]
  · refine hc.2.trans ?_
    rw [show F = fun q => ‖(f-g) q‖ by rfl,
      eLpNorm_norm _ (hf.sub hg).aestronglyMeasurable]
    exact hm
  · filter_upwards [] with η
    let := isProbabilityMeasure_condLaw hn β Q η
    have hg' (q : Config Q n) : g (glue Q q η) = g η :=
      hgext _ _ (fun x hx => glue_of_notMem q η hx)
    have hfi : Integrable (fun q => f (glue Q q η)) (condLaw β Q η) :=
      Integrable.of_bound (hf.comp (continuous_glue Q η).measurable).aestronglyMeasurable Kf
        (Filter.Eventually.of_forall fun q => hKf _)
    refine ⟨integral_nonneg fun _ => norm_nonneg _, ?_⟩
    unfold E F
    simp_rw [hg']
    have hsub := integral_sub hfi (integrable_const (g η))
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] at hsub
    rw [← hsub]
    exact norm_integral_le_integral_norm _

end SigmaModel.MobTrialPairing

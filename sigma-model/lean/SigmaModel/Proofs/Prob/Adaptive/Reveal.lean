module

public import SigmaModel.Statements.Prob.Adaptive

/-!
# Adaptive reveal: `ProbAdaptiveReveal`

P2:L5933. Push the coupled draws through the reveal map, then use the pointwise
tower identity on each marginal. Proof adapted from the project's probability
development.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbAdaptiveReveal.proof : ProbAdaptiveReveal.Stmt := by
  classical
  intro I _ _ X _ _ _ K L _ _ htow hdep pick T _ _ hsub hT z K' L' _ _ hKL
  obtain ⟨γ, ⟨h1, h2⟩, hγ⟩ := hT z
  have hpatch : ∀ (s : Finset I) (x : ∀ i, X i),
      Measurable fun y : ∀ i, X i => probPatch s y x := by
    intro s x
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ s
    · simpa [probPatch, hi] using measurable_pi_apply i
    · simp [probPatch, hi]
  have hf : Measurable fun v : (∀ i, X i) × (∀ i, X i) =>
      ((pick z, probPatch (pick z) v.1 z.2.1, probPatch (pick z) v.2 z.2.2) :
        ProbRevealState I (∀ i, X i)) :=
    measurable_const.prodMk (((hpatch _ _).comp measurable_fst).prodMk
      ((hpatch _ _).comp measurable_snd))
  have hagree : ∀ (s : Finset I) (x y : ∀ i, X i), ∀ i ∈ s, probPatch s x y i = x i :=
    fun s x y i hi => by simp [probPatch, hi]
  constructor
  · ext A hA
    rw [Measure.bind_apply hA K'.measurable.aemeasurable, hγ,
      lintegral_map (K'.measurable_coe hA) hf, (hKL z).1]
    have hleft : ∀ v : (∀ i, X i) × (∀ i, X i),
        K' (pick z, probPatch (pick z) v.1 z.2.1, probPatch (pick z) v.2 z.2.2) A =
          K (pick z) v.1 A := fun v => by
      rw [(hKL _).1, (hdep (pick z) _ v.1 (hagree _ _ _)).1]
    simp_rw [hleft]
    rw [← lintegral_map (f := fun x => K (pick z) x A) ((K (pick z)).measurable_coe hA)
      measurable_fst, h1, ← Measure.bind_apply hA (K (pick z)).measurable.aemeasurable,
      (htow _ _ (hsub z) _).1]
  · ext A hA
    rw [Measure.bind_apply hA L'.measurable.aemeasurable, hγ,
      lintegral_map (L'.measurable_coe hA) hf, (hKL z).2]
    have hright : ∀ v : (∀ i, X i) × (∀ i, X i),
        L' (pick z, probPatch (pick z) v.1 z.2.1, probPatch (pick z) v.2 z.2.2) A =
          L (pick z) v.2 A := fun v => by
      rw [(hKL _).2, (hdep (pick z) _ v.2 (hagree _ _ _)).2]
    simp_rw [hright]
    rw [← lintegral_map (f := fun x => L (pick z) x A) ((L (pick z)).measurable_coe hA)
      measurable_snd, h2, ← Measure.bind_apply hA (L (pick z)).measurable.aemeasurable,
      (htow _ _ (hsub z) _).2]

end SigmaModel

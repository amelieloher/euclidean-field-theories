module

public import SigmaModel.Statements.Cluster.Expansion
public import SigmaModel.Proofs.Cluster.Selection.SelectionWeight
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-!
# ScreenSpinPosteriorLaw
The normalized finite mixture of Gibbs fibers at L6171–L6175.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ScreenSpinPosteriorLaw.proof : ScreenSpinPosteriorLaw.Stmt := by
  classical
  intro n a b t w S _ _ _ _ hn _ β o η e σ J W Z hZ ν
  have hweight (g : ScreenLabels (Site a b)) : 0 ≤ screenPosteriorWeight W J g :=
    (ScreenSelectionWeight.proof W).2.2 J g |>.1
  have hposterior (g : ScreenLabels (Site a b)) : 0 ≤ screenPosterior W J g :=
    div_nonneg (hweight g) hZ.le
  have hsum : ∑ g, screenPosterior W J g = 1 := by
    simp only [screenPosterior, ← Finset.sum_div]
    exact div_self hZ.ne'
  obtain ⟨K, hK, hKe⟩ := Bg.CondUpdateKernel.proof n t w (by omega) β
    (Finset.univ \ screenGrid o S Finset.univ)
  have hprob (g : ScreenLabels (Site a b)) :
      IsProbabilityMeasure (screenSpinFiber hn β o S η σ g) := by
    unfold screenSpinFiber
    rw [← hKe]
    infer_instance
  change IsProbabilityMeasure
    (∑ g, ENNReal.ofReal (screenPosterior W J g) • screenSpinFiber hn β o S η σ g) ∧ _
  constructor
  · constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => hposterior g), hsum, ENNReal.ofReal_one]
  · intro f hf ⟨M, hM⟩
    change (∫ q, f q ∂(∑ g, ENNReal.ofReal (screenPosterior W J g) •
      screenSpinFiber hn β o S η σ g)) = _
    rw [integral_finsetSum_measure]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hposterior g), smul_eq_mul]
      change (screenPosteriorWeight W J g / Z) * _ = _
      exact div_mul_eq_mul_div _ _ _
    · intro g _
      have hi : Integrable f (screenSpinFiber hn β o S η σ g) :=
        Integrable.of_bound hf.aestronglyMeasurable M
          (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hM q)
      exact hi.smul_measure ENNReal.ofReal_ne_top

end SigmaModel

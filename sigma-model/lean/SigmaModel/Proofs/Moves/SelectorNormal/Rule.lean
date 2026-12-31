module

public import SigmaModel.Defs.Moves.Selectors
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# The normalised selector is a probability rule (P2:L1746–1758)

This part of CompactSelectorNormalization uses no derivatives: only a measurable prescribed pass
with values in `[0, 1]`, bounded weights and a continuous majorant `M` of `max t c`.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.CompactSelectorNormalization

/-- A function of the state with a smooth extension on unit fields is measurable. -/
theorem measurable_of_smooth {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    {F : Config X n × Config Y n → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (F ∘ splitState))
      (ambientChart Set.univ)) : Measurable F := by
  have hamb : Continuous fun r : Config X n × Config Y n =>
      fun x => (joinState r x : Amb n) := by
    refine continuous_pi fun x => continuous_subtype_val.comp ?_
    cases x with
    | inl x => exact (continuous_apply x).comp continuous_fst
    | inr y => exact (continuous_apply y).comp continuous_snd
  have h := hF.continuousOn.comp_continuous hamb fun r =>
    CompactLocalCentres.ambientChart_coe Set.univ (joinState r) trivial
  have he : F = fun r => normalizedExtension (F ∘ splitState)
      (fun x => (joinState r x : Amb n)) := by
    funext r
    rw [CompactLocalCentres.normalizedExtension_coe]
    rfl
  rw [he]
  exact h.measurable

theorem normalised_normalized {X Y B : Type*} [DecidableEq B] {block : X → B} {obs : Y → B}
    {n : ℕ} {j : MoveRule X Y B block obs n} (hsel : j.IsSelector) {C c : ℝ} (hc : 0 < c)
    (hfle : ∀ r mark, j.fail (r, mark) ≤ C) {M : ℝ → ℝ} (hM : Continuous M)
    (hMlow : ∀ t, max t c ≤ M t) (P : ℝ → j.State → ℝ) (θ : ℝ) (hPm : Measurable (P θ))
    (hP01 : ∀ r, 0 ≤ P θ r ∧ P θ r ≤ 1) :
    ((j.normalised M P).ruleAt θ).Normalized := by
  obtain ⟨-, hprob, hborel, -, hfmeas, hmap, hsymm, hpath, hfnn⟩ := hsel
  have := hprob
  have hMpos : ∀ t, 0 < M t := fun t => hc.trans_le ((le_max_right _ _).trans (hMlow t))
  have hint : ∀ r, Integrable (fun mark => j.fail (r, mark)) j.reference := fun r => by
    refine Integrable.of_bound (hfmeas.comp measurable_prodMk_left).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun mark => ?_)
    rw [Real.norm_of_nonneg (hfnn _)]
    exact hfle r mark
  have hm0 : ∀ r, 0 ≤ j.mass r := fun r => integral_nonneg fun mark => hfnn _
  have hmm : Measurable fun r : Config X n × Config Y n => j.mass r :=
    (hfmeas.stronglyMeasurable.integral_prod_right' (ν := j.reference)).measurable
  have hMm : Measurable fun r : Config X n × Config Y n => M (j.mass r) :=
    hM.measurable.comp hmm
  have hfail0 : ∀ r mark, 0 ≤ (1 - P θ r) * j.fail (r, mark) / M (j.mass r) := fun r mark =>
    div_nonneg (mul_nonneg (sub_nonneg.mpr (hP01 r).2) (hfnn _)) (hMpos _).le
  refine ⟨hprob, hborel, ?_, ?_, hmap, hsymm, hpath, fun r => ?_, fun z => hfail0 _ _,
    fun r => ⟨?_, ?_⟩⟩
  · exact measurable_const.sub (((measurable_const.sub hPm).mul hmm).div hMm)
  · exact ((measurable_const.sub (hPm.comp measurable_fst)).mul hfmeas).div
      (hMm.comp measurable_fst)
  · have hp := hP01 r
    have hfrac : (1 - P θ r) * j.mass r / M (j.mass r) ≤ 1 := by
      refine (div_le_one (hMpos _)).2 ?_
      refine (mul_le_of_le_one_left (hm0 r) (by linarith [hp.1])).trans ?_
      exact (le_max_left _ _).trans (hMlow _)
    have hfrac0 : 0 ≤ (1 - P θ r) * j.mass r / M (j.mass r) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (hm0 r)) (hMpos _).le
    exact ⟨sub_nonneg.mpr hfrac, sub_le_self _ hfrac0⟩
  · exact ((hint r).const_mul (1 - P θ r)).div_const (M (j.mass r))
  · change 1 - (1 - P θ r) * j.mass r / M (j.mass r) +
      ∫ mark, (1 - P θ r) * j.fail (r, mark) / M (j.mass r) ∂j.reference = 1
    rw [integral_div, integral_const_mul]
    exact sub_add_cancel _ _

end SigmaModel.CompactSelectorNormalization

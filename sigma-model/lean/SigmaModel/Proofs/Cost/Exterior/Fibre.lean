module

public import SigmaModel.Proofs.FormCalc.Subdivision.Integral
public import SigmaModel.Proofs.FormCalc.Subdivision.Measurable
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini

/-! Fibre integrability and measurable test norms for CostOneExterior (L4814–L4819). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostExterior

open FormCalc FormCalc.Subdivision Bg.FibreFields

variable {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ}

theorem measurable_box_section (Q : Finset (Site t w))
    {U : Config (Site t w) n → Idx (Site t w) n p → 𝕜} (hU : Measurable U) :
    Measurable (fun z : Config (Site t w) n × Config Q n => boxArr Q U z.1 z.2) := by
  apply Measurable.of_eval
  intro J
  exact (measurable_pi_apply _).comp
    (hU.comp (Bg.LawKernel.continuous_glue_joint Q).measurable)

/-- A globally square integrable restricted array has square integrable fibres and integrable
conditional cost for any invariant Gibbs update. -/
theorem box_fibre_integrable (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (Bg.condUpdate β Q) = μ)
    (U : Config (Site t w) n → Idx (Site t w) n p → 𝕜) (hU : Measurable U)
    (hLp : MemLp (fun η => arr (fun I : Idx Q n p => U η fun k => ((I k).1, (I k).2)))
      2 μ) (sp : Q → ℝ) :
    (∀ᵐ η ∂μ, MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η)) ∧
      Integrable (fun η => minCost sp (boxCls β Q U η)) μ := by
  let F : Config (Site t w) n → ℝ := fun η =>
    ‖arr (fun I : Idx Q n p => U η fun k => ((I k).1, (I k).2))‖ ^ 2
  have hF : Integrable F μ :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  obtain ⟨ha, hi, _⟩ := Bg.CondLawFubini.proof n t w hn β μ Q hμ ℝ F hF
  have hl : ∀ᵐ η ∂μ, MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η) := by
    filter_upwards [ha] with η hη
    apply (memLp_two_iff_integrable_sq_norm
      (continuous_arr.measurable.comp
        ((measurable_box_section Q hU).comp
          (measurable_prodMk_left (x := η)))).aestronglyMeasurable).mpr
    exact hη
  refine ⟨hl, hi.mono' (measurable_box_cost hn β Q sp U hU).aestronglyMeasurable ?_⟩
  filter_upwards [hl] with η hη
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact minCost_le_integral sp hη

/-- The norm of a fibre class with almost everywhere representatives is a.e. measurable. -/
theorem aemeasurable_box_norm (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (μ : Measure (Config (Site t w) n))
    (U : Config (Site t w) n → Idx (Site t w) n p → 𝕜) (hU : Measurable U)
    (hclass : ∀ᵐ η ∂μ, IsClass (boxCls β Q U η) (boxArr Q U η)) :
    AEMeasurable (fun η => ‖boxCls β Q U η‖) μ := by
  obtain ⟨κ, hκ, hk⟩ := Bg.CondLawKernel.proof n t w hn β Q
  have hext : Measurable (Bg.exterior Q : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (Bg.exterior Q) hext
  have hk' (η : Config (Site t w) n) : κ' η = condLaw β Q η := by
    rw [Kernel.comap_apply, hk]
  let W : Config (Site t w) n × Config Q n → Idx Q n p → 𝕜 := fun z =>
    boxArr Q U z.1 z.2
  have hm := (measurable_section_eLpNorm κ' W (measurable_box_section Q hU)).ennreal_toReal
  apply hm.aemeasurable.congr
  filter_upwards [hclass] with η hη
  change (eLpNorm (fun q => arr (boxArr Q U η q)) 2 (κ' η)).toReal = _
  rw [hk']
  change _ = ‖(boxCls β Q U η).val‖
  rw [Lp.norm_def, eLpNorm_congr_ae hη]

end SigmaModel.CostExterior

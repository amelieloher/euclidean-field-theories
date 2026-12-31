module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-! Measurable box costs for conditional subdivision, L4753–L4756. -/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.FormCalc.Subdivision

/-- The minimal cost of measurable components on a finite conditional box is measurable. -/
theorem measurable_box_cost {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ} (hn : 0 < n)
    (β : ℝ) (E : Finset (Site t w)) (sp : E → ℝ)
    (U : Config (Site t w) n → Idx (Site t w) n p → 𝕜) (hU : Measurable U) :
    Measurable (fun η => minCost sp (boxCls β E U η)) := by
  obtain ⟨κ, hκ, hk⟩ := Bg.CondLawKernel.proof n t w hn β E
  have hext : Measurable (Bg.exterior E : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (Bg.exterior E) hext
  have hk' (η : Config (Site t w) n) : κ' η = condLaw β E η := by
    rw [Kernel.comap_apply, hk]
  let W : Config (Site t w) n × Config E n → Idx E n p → 𝕜 := fun z =>
    boxArr E U z.1 z.2
  have hW : Measurable W := by
    apply Measurable.of_eval
    intro J
    exact (measurable_pi_apply _).comp
      (hU.comp (Bg.LawKernel.continuous_glue_joint E).measurable)
  have hm := (Bg.FibreMeasurable.proof 𝕜 E n p _ κ' (fun _ => inferInstance) sp W hW).1
  have he : (fun η => minCost sp (boxCls β E U η)) = fun η =>
      ‖minPair (extGraph 𝕜 (κ' η) sp p) (cls (κ' η) fun q => W (η, q))‖ ^ 2 := by
    funext η
    rw [hk']
    rfl
  rw [he]
  exact hm.pow_const 2

end SigmaModel.FormCalc.Subdivision

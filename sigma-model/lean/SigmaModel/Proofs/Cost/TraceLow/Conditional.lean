module

public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Defs.FormCalc.Box

/-! Conditional averaging and measurability for the trace estimate, L5115–L5129. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open Bg

/-- A measurable Markov kernel of the conditional spin law, parametrized by full configurations. -/
theorem has_conditional_kernel {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) :
    ∃ κ : Kernel (Config (Site t w) n) (Config Q n),
      IsMarkovKernel κ ∧ ∀ η, κ η = condLaw β Q η := by
  obtain ⟨κ, hκ, h⟩ := Bg.CondLawKernel.proof n t w hn β Q
  have he : Measurable (exterior Q : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)
  let K : Kernel (Config (Site t w) n) (Config Q n) :=
    ⟨condLaw β Q, by rw [show condLaw β Q = κ ∘ exterior Q from
      funext fun η => (h η).symm]; exact κ.measurable.comp he⟩
  exact ⟨K, ⟨isProbabilityMeasure_condLaw hn β Q⟩, fun _ => rfl⟩

/-- Conditional norms of the graph projection are measurable for measurable fields. -/
theorem boxPair_measurable {n t w p : ℕ} (hn : 0 < n) (β r : ℝ)
    (Q : Finset (Site t w)) (U : Config (Site t w) n → FormCalc.Idx (Site t w) n p → ℝ)
    (hU : Measurable U) :
    Measurable (fun η => ‖FormCalc.boxPair β r Q U η‖) ∧
      Measurable (fun η => ‖(FormCalc.boxPair β r Q U η).fst‖) := by
  obtain ⟨κ, hκ, he⟩ := has_conditional_kernel hn β Q
  let W (z : Config (Site t w) n × Config Q n) := FormCalc.boxArr Q U z.1 z.2
  have hW : Measurable W := by
    refine Measurable.of_eval fun I => ?_
    exact (measurable_pi_apply _).comp (hU.comp (Bg.LawKernel.continuous_glue_joint Q).measurable)
  have h := Bg.FibreMeasurable.proof ℝ Q n p _ κ (fun _ => inferInstance)
    (fun _ => r / Real.sqrt β) W hW
  constructor
  · convert h.1 using 1
    funext η
    exact congrArg (fun ν : Measure (Config Q n) =>
      ‖FormCalc.minPair (FormCalc.extGraph ℝ ν (fun _ => r / Real.sqrt β) p)
        (FormCalc.cls ν fun q => W (η, q))‖) (he η).symm
  · convert h.2.1 using 1
    funext η
    exact congrArg (fun ν : Measure (Config Q n) =>
      ‖(FormCalc.minPair (FormCalc.extGraph ℝ ν (fun _ => r / Real.sqrt β) p)
        (FormCalc.cls ν fun q => W (η, q))).fst‖) (he η).symm

/-- Conditional averaging on a finite torus contracts every real moment of order at least one. -/
theorem conditional_moment {n R : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site R R)) (m : ℝ) (hm : 1 ≤ m)
    (f : Config (Site R R) n → ℝ) (hf : Measurable f)
    (hb : ∃ C, ∀ η, ‖f η‖ ≤ C) :
    let μ := torusLaw β R R n
    Measurable (fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η) ∧
    eLpNorm (fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η) (ENNReal.ofReal m) μ ≤
      eLpNorm f (ENNReal.ofReal m) μ := by
  dsimp only
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  obtain ⟨κ, hκ, he⟩ := Bg.CondUpdateKernel.proof n R R hn β Q
  have hinv : μ.bind κ = μ := by
    have h := (Bg.TorusDisintegration.proof n hn β R R).2 Q
    change μ.bind (⇑κ) = μ
    rw [show (⇑κ) = fun η => condUpdate β Q η from funext he]
    exact h
  obtain ⟨C, hC⟩ := hb
  have hmem : MemLp f (ENNReal.ofReal m) (μ.bind κ) := by
    rw [hinv]
    exact MemLp.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hj := Bg.LpTools.proof.2.2.2.2.1 _ _ ℝ μ κ m f hm hmem
  rw [hinv] at hj
  have hnorm : eLpNorm (fun η => ∫ q, f q ∂κ η) (ENNReal.ofReal m) μ ≤
      eLpNorm f (ENNReal.ofReal m) μ := by
    have hfin := hj.2.1.eLpNorm_ne_top
    have hfin' : eLpNorm f (ENNReal.ofReal m) μ ≠ ⊤ := by
      rw [hinv] at hmem
      exact hmem.eLpNorm_ne_top
    apply (ENNReal.toReal_le_toReal hfin hfin').1
    simpa only [toReal_eLpNorm] using hj.2.2
  have hEq (η : Config (Site R R) n) :
      (∫ q, f q ∂κ η) = ∫ q, f (glue Q q η) ∂condLaw β Q η := by
    rw [he η]
    exact integral_map (continuous_glue Q η).measurable.aemeasurable hf.aestronglyMeasurable
  simp_rw [hEq] at hnorm
  refine ⟨?_, hnorm⟩
  simpa only [← hEq] using hf.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable

end SigmaModel.CostTraceLow

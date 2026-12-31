module

public import SigmaModel.Statements.Bg.Oper.TraceClass
public import SigmaModel.Proofs.Bg.Oper.Kernels.Compact
public import SigmaModel.Proofs.Bg.Oper.Kernels.Product

/-!
# TraceKernelOperator and TraceIteratedKernel (L275–L284, L7282–L7286)

Continuous kernels on the compact row space are square-integrable under the finite row measure.
Kernel composition gives the operator powers.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg

namespace OperatorPowers

theorem memLp_of_measurable_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem memLp_of_continuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact memLp_of_measurable_bounded hf.measurable (fun x => hC x (Set.mem_univ x))

end OperatorPowers

theorem TraceKernelOperator.proof : TraceKernelOperator.Stmt := by
  intro X _ _ _ _ _ μ _ k hk
  have h : MemLp k 2 (μ.prod μ) := OperatorPowers.memLp_of_continuous hk
  exact ⟨HSKernelOperator.proof X X μ μ k h, HSKernelCompact.proof X X μ μ k h⟩

section Iteration

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem continuous_kernelComp {k l : X × X → ℂ}
    (hk : Continuous k) (hl : Continuous l) : Continuous (kernelComp μ k l) := by
  let F (p : X × X) (y : X) := k (p.1, y) * l (y, p.2)
  have hF : Continuous (fun q : (X × X) × X => F q.1 q.2) := by
    dsimp [F]
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  change Continuous (fun p => ∫ y, F p y ∂μ)
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro p
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun p => Filter.Eventually.of_forall (fun y => hC (p, y) (Set.mem_univ _))
  · exact Filter.Eventually.of_forall fun y =>
      hF.comp (continuous_id.prodMk continuous_const)

end Iteration

theorem TraceIteratedKernel.proof : TraceIteratedKernel.Stmt := by
  intro X _ _ _ _ _ μ _ k hk A hA m hm
  have hk₂ := OperatorPowers.memLp_of_continuous (μ := μ.prod μ) hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  induction j with
  | zero => simpa only [Nat.zero_add, kernelPow, pow_one] using And.intro hk (And.intro hk₂ hA)
  | succ j ih =>
      obtain ⟨hc, h₂, hrep⟩ := ih (by omega)
      have hprod := HSKernelProduct.proof X X μ μ _ h₂ _ hrep X μ k A hk₂ hA
      change Continuous (kernelComp μ (kernelPow μ k (j + 1)) k) ∧
        MemLp (kernelComp μ (kernelPow μ k (j + 1)) k) 2 (μ.prod μ) ∧ _
      refine ⟨continuous_kernelComp hc hk, hprod.2.1, ?_⟩
      rw [show j.succ + 1 = (j + 1) + 1 from rfl, pow_succ]
      exact hprod.2.2

end SigmaModel.Bg

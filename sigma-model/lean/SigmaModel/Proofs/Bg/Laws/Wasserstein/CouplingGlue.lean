module

public import SigmaModel.Statements.Bg.Laws.Wasserstein
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Gluing couplings

Proves `CouplingGlue.Stmt` for the triangle steps at L8268–L8278 and L8299–L8304.
The two conditional kernels over the common marginal give a product kernel.



-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

theorem CouplingGlue.proof : CouplingGlue.Stmt := by
  intro X Y Z _ _ _ _ _ μ ν ξ _ π σ hπ hσ
  have : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure Y => m Set.univ) hπ.2
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using h
  have : IsProbabilityMeasure σ := by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure Y => m Set.univ) hσ.1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
  have : Nonempty X := (nonempty_of_isProbabilityMeasure π).map Prod.fst
  have : Nonempty Z := (nonempty_of_isProbabilityMeasure σ).map Prod.snd
  set swapped : Measure (Y × X) := π.map Prod.swap with hswapped
  have : IsProbabilityMeasure swapped := by rw [hswapped]; infer_instance
  have hleft : ν ⊗ₘ swapped.condKernel = swapped := by
    have hfst : swapped.fst = ν := by
      rw [Measure.fst, hswapped, Measure.map_map measurable_fst measurable_swap]
      exact hπ.2
    conv_rhs => rw [← swapped.disintegrate swapped.condKernel, hfst]
  have hright : ν ⊗ₘ σ.condKernel = σ := by
    have hfst : σ.fst = ν := hσ.1
    conv_rhs => rw [← σ.disintegrate σ.condKernel, hfst]
  let joint := ν ⊗ₘ (swapped.condKernel ×ₖ σ.condKernel)
  let reorder : Y × X × Z → X × Y × Z := fun p => (p.2.1, p.1, p.2.2)
  have hreorder : Measurable reorder := by fun_prop
  refine ⟨joint.map reorder, ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) hreorder]
    have hmap : joint.map (Prod.map id Prod.fst) = swapped := by
      rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod, hleft]
    change joint.map (Prod.swap ∘ Prod.map id Prod.fst) = π
    rw [← Measure.map_map measurable_swap (by fun_prop), hmap, hswapped,
      Measure.map_map measurable_swap measurable_swap]
    simp
  · rw [Measure.map_map measurable_snd hreorder]
    change joint.map (Prod.map id Prod.snd) = σ
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, hright]

/-- Projecting the glued law to its endpoints keeps the two outer marginals. -/
theorem CouplingGlue.endpoints {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    {π : Measure (X × Y)} {σ : Measure (Y × Z)} {γ : Measure (X × Y × Z)}
    (hπ : IsCoupling μ ν π) (hσ : IsCoupling ν ξ σ)
    (hγ₁ : γ.map (fun p => (p.1, p.2.1)) = π) (hγ₂ : γ.map Prod.snd = σ) :
    IsCoupling μ ξ (γ.map fun p => (p.1, p.2.2)) := by
  constructor
  · rw [Measure.map_map measurable_fst (by fun_prop), ← hπ.1, ← hγ₁,
      Measure.map_map measurable_fst (by fun_prop)]
    rfl
  · rw [Measure.map_map measurable_snd (by fun_prop), ← hσ.2, ← hγ₂,
      Measure.map_map measurable_snd measurable_snd]
    rfl

end SigmaModel.Bg

module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Lifting spin draws through a posterior (P2:L4573–4582, L4604)

A forward kernel can be made to sample the posterior's good output set at every input.
This preserves the joint law and makes the posterior factorization pointwise.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel.CalReferenceDraws

/-- Lift a joint law through a posterior for the output map, with the factorization valid
at every input of the lifted kernel. -/
theorem exists_posterior_lift {X Y Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    [StandardBorelSpace Y] [Nonempty Y]
    (J : Measure (X × Y)) [IsProbabilityMeasure J] (ρ : Measure Ω)
    {F : Ω → Y} (hF : Measurable F)
    (κ : Kernel Y Ω) [IsMarkovKernel κ]
    (hY : J.map Prod.snd = ρ.map F)
    (hκ : (ρ.map F) ⊗ₘ κ = ρ.map (fun ω => (F ω, ω))) :
    ∃ O : Kernel X Ω, IsMarkovKernel O ∧
      ((J.map Prod.fst) ⊗ₘ O).map (Prod.map id F) = J ∧ O ∘ₘ (J.map Prod.fst) = ρ ∧
      ∀ x, O x = κ ∘ₘ ((O x).map F) := by
  classical
  let ν := J.map Prod.fst
  let μ := J.map Prod.snd
  let K := condDistrib Prod.snd Prod.fst J
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hK : ν ⊗ₘ K = J := by
    rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
    exact Measure.map_id
  have hμ : K ∘ₘ ν = μ := by
    rw [← Measure.snd_compProd, hK]
    rfl
  have hμρ : μ = ρ.map F := hY
  have hκ' : μ ⊗ₘ κ = ρ.map (fun ω => (F ω, ω)) := hμρ.symm ▸ hκ
  have hgraph : Measurable (fun ω => (F ω, ω)) := hF.prodMk measurable_id
  have hdiag : Measurable (Function.diag : Y → Y × Y) :=
    measurable_id.prodMk measurable_id
  have hp : μ ⊗ₘ κ.map F = μ ⊗ₘ Kernel.id := by
    rw [Measure.compProd_map hF, hκ', Measure.compProd_id, hμρ,
      Measure.map_map (measurable_id.prodMap hF) hgraph,
      Measure.map_map hdiag hF]
    rfl
  have hgood := Kernel.ae_eq_of_compProd_eq hp
  obtain ⟨N, hN, hmN, hμN⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hfix (q) (hq : q ∉ N) : (κ.map F) q = Kernel.id q := by
    by_contra h
    exact hq (hN h)
  have hn : ∀ᵐ x ∂ν, K x N = 0 := by
    have he : ∫⁻ x, K x N ∂ν = 0 := by
      rw [← Measure.bind_apply hmN (Kernel.aemeasurable K)]
      exact congrArg (fun m : Measure Y => m N) hμ |>.trans hμN
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe K hmN)).mp he
  have hKmeas : MeasurableSet {x | K x N = 0} :=
    Kernel.measurable_coe K hmN (measurableSet_singleton 0)
  let K' := Kernel.piecewise hKmeas K (Kernel.const X μ)
  have hK' : K' =ᵐ[ν] K := hn.mono fun x hx => by simp [K', Kernel.piecewise_apply, hx]
  have hnull (x) : K' x N = 0 := by
    by_cases hx : K x N = 0 <;>
      simp [K', Kernel.piecewise_apply, hx, hμN]
  have hpreserve (x) : (κ.map F) ∘ₘ K' x = K' x := by
    have hh : (κ.map F) =ᵐ[K' x] Kernel.id := by
      exact (ae_iff.mpr (measure_mono_null (fun q h => by
        by_contra hq
        exact h (hfix q hq)) (hnull x)))
    rw [Measure.comp_congr hh, Measure.id_comp]
  let O := κ ∘ₖ K'
  have hmap : O.map F = K' := by
    rw [Kernel.map_comp]
    exact DFunLike.ext _ _ hpreserve
  refine ⟨O, inferInstance, ?_, ?_, fun x => ?_⟩
  · rw [← Measure.compProd_map hF, hmap, Measure.compProd_congr hK', hK]
  · change O ∘ₘ ν = ρ
    rw [← Measure.comp_assoc, Measure.comp_congr hK', hμ, ← Measure.snd_compProd,
      hκ', Measure.snd, Measure.map_map measurable_snd hgraph]
    exact Measure.map_id
  · rw [← Kernel.map_apply _ hF, hmap]
    rfl

end SigmaModel.CalReferenceDraws


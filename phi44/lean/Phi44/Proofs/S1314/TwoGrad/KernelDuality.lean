module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pairing across a joint law

Step 6 moves a conditional expectation from one factor of a
pairing to the other. The two disintegrations of the joint law
give the same integral, with integrability from its two marginals.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace Phi44.Proofs.TwoGrad

/-- Fubini for the binding of probability kernels. -/
public theorem integral_probability_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → Measure Y)
    (hK : Measurable K) (hp : ∀ x, IsProbabilityMeasure (K x))
    (f : Y → ℂ) (hf : Integrable f (μ.bind K)) :
    (∫ y, f y ∂μ.bind K) = ∫ x, ∫ y, f y ∂K x ∂μ := by
  let k : Kernel X Y := ⟨K, hK⟩
  have _hk : IsMarkovKernel k := ⟨hp⟩
  have he : (k ∘ₖ Kernel.const Unit μ) () = μ.bind K := rfl
  exact he ▸ ProbabilityTheory.Kernel.integral_comp (η := k) (κ := Kernel.const Unit μ) (a := ())
    (he.symm ▸ hf)

private theorem inner_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']


/-- The first coordinate of the forward joint law has the starting law. -/
public theorem forward_graph_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : X → Measure Y)
    (hK : Measurable fun x => (K x).map fun y => (x, y))
    (hP : ∀ x, IsProbabilityMeasure (K x)) :
    (μ.bind fun x => (K x).map fun y => (x, y)).map Prod.fst = μ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.bind_apply (measurable_fst hs) hK.aemeasurable]
  have he (x : X) :
      ((K x).map fun y => (x, y)) (Prod.fst ⁻¹' s) = s.indicator 1 x := by
    have := hP x
    rw [Measure.map_apply measurable_prodMk_left (measurable_fst hs)]
    by_cases hx : x ∈ s
    · have hpre : (fun y : Y => (x, y)) ⁻¹' (Prod.fst ⁻¹' s) = Set.univ := by ext y; simp [hx]
      rw [hpre, measure_univ, Set.indicator_of_mem hx]
      rfl
    · have hpre : (fun y : Y => (x, y)) ⁻¹' (Prod.fst ⁻¹' s) = ∅ := by ext y; simp [hx]
      rw [hpre, measure_empty, Set.indicator_of_notMem hx]
  simp_rw [he]
  rw [lintegral_indicator hs, Pi.one_def, setLIntegral_const, one_mul]

/-- The second coordinate of the backward joint law has the ending law. -/
public theorem backward_graph_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (K : Y → Measure X)
    (hK : Measurable fun y => (K y).map fun x => (x, y))
    (hP : ∀ y, IsProbabilityMeasure (K y)) :
    (ν.bind fun y => (K y).map fun x => (x, y)).map Prod.snd = ν := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.bind_apply (measurable_snd hs) hK.aemeasurable]
  have he (y : Y) :
      ((K y).map fun x => (x, y)) (Prod.snd ⁻¹' s) = s.indicator 1 y := by
    have := hP y
    rw [Measure.map_apply measurable_prodMk_right (measurable_snd hs)]
    by_cases hy : y ∈ s
    · have hpre : (fun x : X => (x, y)) ⁻¹' (Prod.snd ⁻¹' s) = Set.univ := by ext x; simp [hy]
      rw [hpre, measure_univ, Set.indicator_of_mem hy]
      rfl
    · have hpre : (fun x : X => (x, y)) ⁻¹' (Prod.snd ⁻¹' s) = ∅ := by ext x; simp [hy]
      rw [hpre, measure_empty, Set.indicator_of_notMem hy]
  simp_rw [he]
  rw [lintegral_indicator hs, Pi.one_def, setLIntegral_const, one_mul]

/-- Swap the forward and backward expectations inside a pairing,
when the kernels describe the same joint law. -/
public theorem joint_pairing {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Measure (X × Y)) (M : X → Measure Y) (N : Y → Measure X)
    (hF : Measurable fun x => (M x).map fun y => (x, y))
    (hB : Measurable fun y => (N y).map fun x => (x, y))
    (hMp : ∀ x, IsProbabilityMeasure (M x)) (hNp : ∀ y, IsProbabilityMeasure (N y))
    (hJF : J = μ.bind fun x => (M x).map fun y => (x, y))
    (hJB : J = ν.bind fun y => (N y).map fun x => (x, y))
    (hx : J.map Prod.fst = μ) (hy : J.map Prod.snd = ν)
    (f : X → ℂ) (g : Y → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    (∫ x, conj (f x) * (∫ y, g y ∂M x) ∂μ) =
      ∫ y, conj (∫ x, f x ∂N y) * g y ∂ν := by
  let U (p : X × Y) := conj (f p.1) * g p.2
  have hU : Integrable U J := inner_integrable
    (hf.comp_measurePreserving ⟨measurable_fst, hx⟩)
    (hg.comp_measurePreserving ⟨measurable_snd, hy⟩)
  have hJF' := hJF ▸ hU
  have hJB' := hJB ▸ hU
  have hMp' (x : X) : IsProbabilityMeasure ((M x).map fun y => (x, y)) :=
    let _ := hMp x
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance
  have hNp' (y : Y) : IsProbabilityMeasure ((N y).map fun x => (x, y)) :=
    let _ := hNp y
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_right.aemeasurable).mpr inferInstance
  have hFint := integral_probability_bind μ _ hF hMp' U hJF'
  have hBint := integral_probability_bind ν _ hB hNp' U hJB'
  rw [← hJF] at hFint
  rw [← hJB] at hBint
  have hFx : ∀ᵐ x ∂μ, AEStronglyMeasurable U ((M x).map fun y => (x, y)) :=
    (hF.aemeasurable.ae_of_bind hJF'.aestronglyMeasurable.aemeasurable).mono fun _ h => h.aestronglyMeasurable
  have hBy : ∀ᵐ y ∂ν, AEStronglyMeasurable U ((N y).map fun x => (x, y)) :=
    (hB.aemeasurable.ae_of_bind hJB'.aestronglyMeasurable.aemeasurable).mono fun _ h => h.aestronglyMeasurable
  calc
    _ = ∫ x, (∫ p, U p ∂(M x).map fun y => (x, y)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hFx] with x hx
      rw [integral_map measurable_prodMk_left.aemeasurable hx]
      exact (integral_const_mul _ _).symm
    _ = ∫ p, U p ∂J := hFint.symm
    _ = ∫ y, (∫ p, U p ∂(N y).map fun x => (x, y)) ∂ν := hBint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hBy] with y hy
      rw [integral_map measurable_prodMk_right.aemeasurable hy]
      simp only [U, integral_mul_const, integral_conj]

end Phi44.Proofs.TwoGrad

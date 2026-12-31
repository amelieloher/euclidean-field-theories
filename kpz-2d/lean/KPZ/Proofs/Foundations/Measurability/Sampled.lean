module

public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Integrals against the sampled law with a path factor

Definition 8.1. The density of `pathSampledLaw` with respect to `P ⊗ₘ (bridgeKernel s t ∘ₖ ν)`
is jointly measurable, and `M⁻¹ M = 1` almost surely gives the integrals of functions of the
sample point and the disintegration of `pathSampledLaw`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.Measurability

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The density of the sampled law with a path factor is jointly measurable. -/
theorem measurable_density (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) [IsSFiniteKernel ν] {G : Path → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : Ω × Path => (pathMass η d v ξ I s t ν G p.1)⁻¹ *
      (G p.2 * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.2 p.1)) :=
  ((measurable_pathMass η hd hv hl hξ hI s t ν hG).comp measurable_fst).inv.mul
    ((measurable_factor η hd hv hl hξ hI s t hG).comp measurable_swap)

/-- Integrals of functions of the sample point against the sampled law. -/
theorem lintegral_fst_pathSampledLaw (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] {G : Path → ℝ≥0∞} (hG : Measurable G)
    (hae : ∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤)
    {A : Ω → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ p, A p.1 ∂pathSampledLaw η d v P ξ I s t ν G = ∫⁻ ω, A ω ∂P := by
  have hρ := measurable_density η hd hv hl hξ hI s t ν hG
  have hf : ∀ ω, Measurable fun X => G X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) := fun ω =>
    (measurable_factor η hd hv hl hξ hI s t hG).comp (measurable_id.prodMk measurable_const)
  have hA' : Measurable fun p : Ω × Path => A p.1 := hA.comp measurable_fst
  unfold pathSampledLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ hA',
    Measure.lintegral_compProd (hρ.mul hA')]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with ω ⟨h0, htop⟩
  have hm : Measurable fun X : Path => (pathMass η d v ξ I s t ν G ω)⁻¹ *
      (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) :=
    (hf ω).const_mul _
  simp only [Pi.mul_apply]
  rw [lintegral_mul_const _ hm, lintegral_const_mul _ (hf ω),
    ← pathMass_eq_lintegral_comp η ξ I s t ν hf ω, ENNReal.inv_mul_cancel h0 htop, one_mul]

/-- The sampled law is `P ⊗ₘ K` for a Markov kernel `K` of fiber laws, equal almost surely to the
normalised reweighted path law. -/
theorem exists_fiberKernel (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] {G : Path → ℝ≥0∞} (hG : Measurable G)
    (hae : ∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤) :
    ∃ K : Kernel Ω Path, IsMarkovKernel K ∧
      (∀ᵐ ω ∂P, K ω = ((bridgeKernel s t ∘ₖ ν) ω).withDensity (fun X =>
        (pathMass η d v ξ I s t ν G ω)⁻¹ *
          (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)))) ∧
      pathSampledLaw η d v P ξ I s t ν G = P ⊗ₘ K := by
  classical
  have hρ := measurable_density η hd hv hl hξ hI s t ν hG
  have hM := measurable_pathMass η hd hv hl hξ hI s t ν hG
  have hf : ∀ ω, Measurable fun X => G X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) := fun ω =>
    (measurable_factor η hd hv hl hξ hI s t hG).comp (measurable_id.prodMk measurable_const)
  let ρ : Ω → Path → ℝ≥0∞ := fun ω X => (pathMass η d v ξ I s t ν G ω)⁻¹ *
    (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω))
  have hρ' : Measurable (Function.uncurry ρ) := hρ
  let L : Kernel Ω Path := (bridgeKernel s t ∘ₖ ν).withDensity ρ
  have hL : ∀ ω, L ω = ((bridgeKernel s t ∘ₖ ν) ω).withDensity (ρ ω) :=
    Kernel.withDensity_apply _ hρ'
  let A : Set Ω := {ω | pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤}
  have hA : MeasurableSet A :=
    (hM (measurableSet_singleton 0).compl).inter (hM (measurableSet_singleton ⊤).compl)
  let K : Kernel Ω Path :=
    ⟨fun ω => if ω ∈ A then L ω else Measure.dirac 0,
      L.measurable.ite hA measurable_const⟩
  have hK : ∀ ω, K ω = if ω ∈ A then L ω else Measure.dirac 0 := fun _ => rfl
  have hnorm : ∀ ω ∈ A, ∫⁻ X, ρ ω X ∂(bridgeKernel s t ∘ₖ ν) ω = 1 := by
    rintro ω ⟨h0, htop⟩
    simp only [ρ]
    rw [lintegral_const_mul _ (hf ω),
      ← pathMass_eq_lintegral_comp η ξ I s t ν hf ω, ENNReal.inv_mul_cancel h0 htop]
  have hKL : ∀ᵐ ω ∂P, K ω = L ω := by
    filter_upwards [hae] with ω hω
    have hω' : ω ∈ A := hω
    simp [hK, hω']
  have hmk : IsMarkovKernel K := ⟨fun ω => ⟨by
    by_cases h : ω ∈ A
    · rw [hK]
      simp only [h, ite_true]
      rw [hL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hnorm ω h
    · rw [hK]
      simp only [h, ite_false]
      exact measure_univ⟩⟩
  refine ⟨K, hmk, ?_, ?_⟩
  · filter_upwards [hKL] with ω hω
    rw [hω, hL]
  · refine Measure.ext fun S hS => ?_
    unfold pathSampledLaw
    rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      Measure.lintegral_compProd (hρ.indicator hS)]
    refine lintegral_congr_ae ?_
    filter_upwards [hKL] with ω hω
    rw [hω, Kernel.withDensity_apply' _ hρ', ← lintegral_indicator (measurable_prodMk_left hS)]
    rfl

end KPZ.Foundations.Measurability

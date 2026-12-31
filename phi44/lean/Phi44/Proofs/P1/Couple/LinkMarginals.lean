module

public import Phi44.Statements.S1011.OneLink
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Prod

/-! The averaged link laws are the actual lower-level marginals of the
observation chain, as used in paper lines 3287–3297 and 3322. -/

namespace Phi44.Proofs

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-- A measurable family of energies gives measurable Gibbs expectations of nonnegative tests. -/
public theorem coupling_lintegral_gibbsLaw_measurable {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    {W : Ω → (X → ℝ) → ℝ} (hW : Measurable (Function.uncurry W))
    {f : (X → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun y => ∫⁻ x, f x ∂gibbsLaw (W y) := by
  let d (y : Ω) (x : X → ℝ) :=
    ENNReal.ofReal (Real.exp (-W y x) / ∫ z, Real.exp (-W y z))
  have hd : Measurable (fun z : Ω × (X → ℝ) => Real.exp (-W z.1 z.2)) := hW.neg.exp
  have hZ : Measurable (fun y => ∫ x, Real.exp (-W y x)) :=
    hd.stronglyMeasurable.integral_prod_right'.measurable
  have hdm : Measurable (Function.uncurry d) := (hd.div (hZ.comp measurable_fst)).ennreal_ofReal
  let κ := (Kernel.const Ω (volume : Measure (X → ℝ))).withDensity d
  have hk (y : Ω) : κ y = gibbsLaw (W y) := by
    rw [Kernel.withDensity_apply _ hdm, Kernel.const_apply]
    rfl
  simp_rw [← hk]
  exact hf.lintegral_kernel

private theorem gibbsDensity_measurableSet {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    {W : Ω → (X → ℝ) → ℝ} (hW : Measurable (Function.uncurry W)) :
    MeasurableSet {y | HasGibbsDensity (W y)} := by
  have hd : Measurable (fun z : Ω × (X → ℝ) => Real.exp (-W z.1 z.2)) := hW.neg.exp
  have hdm : Measurable (fun y => ∫⁻ x : X → ℝ, ENNReal.ofReal (Real.exp (-W y x))) :=
    hd.ennreal_ofReal.lintegral_prod_right'
  have he : {y | HasGibbsDensity (W y)} =
      {y | (∫⁻ x : X → ℝ, ENNReal.ofReal (Real.exp (-W y x))) < ⊤} := by
    ext y
    have hh : Measurable (fun x => Real.exp (-W y x)) := hd.comp (measurable_const.prodMk measurable_id)
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hasGibbsDensity_iff_integrable]
    exact ⟨fun h => (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      (Real.exp_pos (-W y x)).le)).mp h.2, fun h => ⟨hh.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos (-W y x)).le)).mpr h⟩⟩
  rw [he]
  exact measurableSet_lt hdm measurable_const

/-- Transporting a posterior family along its conditional-mean map gives
the density premise of the link estimate and the mixture identity for the
lower marginal. This covers both the block and the first observation. -/
public theorem coupling_link_mixture {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    (η : Measure Ω) (a : Ω → X → ℝ) (ha : Measurable a)
    (κ : Kernel Ω (X → ℝ)) [IsMarkovKernel κ] (μ : Measure (X → ℝ)) (hμ : κ ∘ₘ η = μ)
    (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (hV : Measurable V)
    (hk : ∀ y, κ y = linkLaw S V (a y))
    (hD : ∀ y, HasGibbsDensity (fun x => (1 / 2) * ((x - a y) ⬝ᵥ (S⁻¹ *ᵥ (x - a y))) + V x)) :
    (∀ᵐ u ∂η.map a, HasGibbsDensity (fun x => (1 / 2) * ((x - u) ⬝ᵥ (S⁻¹ *ᵥ (x - u))) + V x)) ∧
      ∀ f : (X → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ u, ∫⁻ x, f x ∂linkLaw S V u ∂η.map a) = ∫⁻ x, f x ∂μ := by
  let W (u x : X → ℝ) := (1 / 2) * ((x - u) ⬝ᵥ (S⁻¹ *ᵥ (x - u))) + V x
  have hW : Measurable (Function.uncurry W) := by
    unfold Function.uncurry W Matrix.mulVec dotProduct
    fun_prop
  refine ⟨?_, fun f hf => ?_⟩
  · exact (ae_map_iff ha.aemeasurable (gibbsDensity_measurableSet hW)).mpr
      (Eventually.of_forall hD)
  · change (∫⁻ u, ∫⁻ x, f x ∂gibbsLaw (W u) ∂η.map a) = _
    rw [lintegral_map (coupling_lintegral_gibbsLaw_measurable hW hf) ha, ← hμ]
    simp_rw [show ∀ y, gibbsLaw (W (a y)) = κ y from fun y => (hk y).symm]
    exact (Measure.lintegral_bind (Kernel.aemeasurable κ) hf.aemeasurable).symm

end Phi44.Proofs

module

public import Phi44.Statements.S1011.OneLink
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable initial laws for the Hamiltonian coupling

Start with independent positions, keeping the Gaussian coordinate centred until the
final translation by the mean. At means where the Gibbs measure is zero use a Dirac
position instead. The Gaussian marginal is then valid at every mean.
-/

public section

namespace Phi44.Proofs.Link

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem measurable_linkLaw (S : Matrix X X ℝ) {V : (X → ℝ) → ℝ}
    (hV : Measurable V) : Measurable (linkLaw S V) := by
  let f : (X → ℝ) × (X → ℝ) → ℝ := fun p =>
    Real.exp (-((1 / 2) * ((p.2 - p.1) ⬝ᵥ (S⁻¹ *ᵥ (p.2 - p.1))) + V p.2))
  have hf : Measurable f := by
    unfold f
    apply Real.continuous_exp.measurable.comp
    refine Measurable.neg ((measurable_const.mul ?_).add (hV.comp measurable_snd))
    unfold dotProduct Matrix.mulVec
    fun_prop
  have hn : Measurable (fun a => ∫ x, f (a, x)) := hf.stronglyMeasurable.integral_prod_right'.measurable
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let g : (X → ℝ) × (X → ℝ) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (f p / ∫ x, f (p.1, x))
  have hg : Measurable g := (hf.div (hn.comp measurable_fst)).ennreal_ofReal
  simpa only [linkLaw, gibbsLaw, tilted_apply' _ _ hs, g, f] using
    (hg.lintegral_prod_right' (ν := volume.restrict s))

/-- The probability version of the link law, with a default at nonnormalisable means. -/
noncomputable def positionKernel (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) : Kernel (X → ℝ) (X → ℝ) where
  toFun a := if linkLaw S V a Set.univ = 1 then linkLaw S V a else Measure.dirac 0
  measurable' := (measurable_linkLaw S hV).piecewise
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_linkLaw S hV) (measurableSet_singleton 1)) measurable_const

instance (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (hV : Measurable V) :
    IsMarkovKernel (positionKernel S V hV) where
  isProbabilityMeasure a := by
    change IsProbabilityMeasure
      (if linkLaw S V a Set.univ = 1 then linkLaw S V a else Measure.dirac 0)
    split
    · exact ⟨‹_›⟩
    · infer_instance

/-- At every normalisable mean the probability kernel has the prescribed law. -/
theorem positionKernel_apply (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (a : X → ℝ) (ha : HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ) :
    positionKernel S V hV a = linkLaw S V a := by
  have : IsProbabilityMeasure (linkLaw S V a) := ha.isProbabilityMeasure
  change (if linkLaw S V a Set.univ = 1 then linkLaw S V a else Measure.dirac 0) = _
  exact ite_eq_left (measure_univ (μ := linkLaw S V a))

instance (S : Matrix X X ℝ) : IsProbabilityMeasure (centredGaussian S) := by
  unfold centredGaussian
  exact Measure.isProbabilityMeasure_map_iff (by fun_prop) |>.mpr inferInstance

/-- Independent initial positions with the second coordinate centred. -/
noncomputable def initialKernel (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ)) :=
  (positionKernel S V hV).prod (Kernel.const _ (centredGaussian S))

instance (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (hV : Measurable V) :
    IsMarkovKernel (initialKernel S V hV) := by
  unfold initialKernel
  infer_instance

/-- The independent kernel is given by the product of its two conditional laws. -/
private theorem initialKernel_apply (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (a : X → ℝ) :
    initialKernel S V hV a = (positionKernel S V hV a).prod (centredGaussian S) := by
  simp [initialKernel, Kernel.prod_apply]

/-- Push a kernel forward under a measurable map that may also read its input. -/
noncomputable def mapWithMean {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (κ : Kernel A B) [IsMarkovKernel κ]
    (f : A × B → C) : Kernel A C :=
  ((Kernel.id : Kernel A A).prod κ).map f

theorem isMarkovKernel_mapWithMean {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel A B) [IsMarkovKernel κ] {f : A × B → C} (hf : Measurable f) :
    IsMarkovKernel (mapWithMean κ f) :=
  Kernel.IsMarkovKernel.map _ hf

/-- At each input, the pushforward acts by the corresponding section of the map. -/
theorem mapWithMean_apply {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (κ : Kernel A B) [IsMarkovKernel κ]
    {f : A × B → C} (hf : Measurable f) (a : A) :
    mapWithMean κ f a = (κ a).map (fun b => f (a, b)) := by
  ext s hs
  rw [mapWithMean, Kernel.map_apply' _ hf _ hs, Kernel.prod_apply' _ _ _ (hf hs),
    Kernel.id_apply, lintegral_dirac']
  · exact (Measure.map_apply (f := fun b => f (a, b))
      (hf.comp measurable_prodMk_left) hs).symm
  · simpa only [Kernel.const_apply] using
      (Kernel.measurable_kernel_prodMk_left
        (κ := Kernel.const A (κ a)) (hf hs))

variable {X : Type*}

/-- Restore the mean in the Gaussian coordinate. -/
noncomputable def restoreMean
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ] :
    Kernel (X → ℝ) ((X → ℝ) × (X → ℝ)) :=
  mapWithMean κ fun p => (p.2.1, p.1 + p.2.2)

instance (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ] :
    IsMarkovKernel (restoreMean κ) := by
  exact isMarkovKernel_mapWithMean κ (by fun_prop)

/-- The probability kernel with the Gaussian coordinate translated by its input. -/
private theorem restoreMean_apply
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ] (a : X → ℝ) :
    restoreMean κ a = (κ a).map (fun p => (p.1, a + p.2)) :=
  mapWithMean_apply κ (by fun_prop) a

/-- Translation of the Gaussian coordinate preserves the position marginal. -/
private theorem restoreMean_fst
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ] (a : X → ℝ) :
    (restoreMean κ a).map Prod.fst = (κ a).map Prod.fst := by
  rw [restoreMean_apply, Measure.map_map measurable_fst (by fun_prop)]
  rfl

/-- Subtracting the mean recovers the original centred marginal. -/
private theorem restoreMean_snd_sub
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ] (a : X → ℝ) :
    (restoreMean κ a).map (fun p => p.2 - a) = (κ a).map Prod.snd := by
  rw [restoreMean_apply, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  exact add_sub_cancel_left a p.2

variable [Fintype X] [DecidableEq X]

/-- At every normalisable mean the initial coupling has the Gibbs first marginal. -/
theorem initial_fst (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (a : X → ℝ) (ha : HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ) :
    (restoreMean (initialKernel S V hV) a).map Prod.fst = linkLaw S V a := by
  rw [restoreMean_fst, initialKernel_apply, Measure.map_fst_prod, measure_univ, one_smul,
    positionKernel_apply S V hV a ha]

/-- The centred Gaussian marginal holds even at means with no Gibbs law. -/
theorem initial_snd_sub (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (a : X → ℝ) :
    (restoreMean (initialKernel S V hV) a).map (fun p => p.2 - a) = centredGaussian S := by
  rw [restoreMean_snd_sub, initialKernel_apply, Measure.map_snd_prod, measure_univ, one_smul]

/-- Integrate a nonnegative test of the initial pair at a normalisable mean. -/
theorem lintegral_initial (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (a : X → ℝ) (ha : HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ)
    {f : (X → ℝ) × (X → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂restoreMean (initialKernel S V hV) a) =
      ∫⁻ x, ∫⁻ y, f (x, a + y) ∂centredGaussian S ∂linkLaw S V a := by
  rw [restoreMean_apply, lintegral_map hf (by fun_prop), initialKernel_apply,
    lintegral_prod _ (by fun_prop), positionKernel_apply S V hV a ha]

end Phi44.Proofs.Link

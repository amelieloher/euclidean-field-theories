module

public import SigmaModel.Defs.Spins
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! A normalized density kernel for TiltNoiseCoupling (P2:L5597–5603). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltNoiseCoupling

/-- A jointly measurable density defines a Markov kernel that agrees with its normalized
density measure wherever the mass is positive and finite. -/
theorem exists_normalized_density_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∃ K : Kernel X Y, IsMarkovKernel K ∧
      ∀ x, let ν := μ.withDensity (fun y => f (x, y))
        ν Set.univ ≠ 0 → ν Set.univ ≠ ⊤ → K x = normalize ν := by
  classical
  let ν (x : X) := μ.withDensity (fun y => f (x, y))
  let m (x : X) := ν x Set.univ
  have hν (s : Set Y) (hs : MeasurableSet s) : Measurable fun x => ν x s := by
    simp only [ν, withDensity_apply _ hs]
    exact hf.lintegral_prod_right'
  have hm : Measurable m := hν _ MeasurableSet.univ
  have hbad : MeasurableSet {x | m x = 0 ∨ m x = ⊤} :=
    (hm (measurableSet_singleton 0)).union (hm (measurableSet_singleton ⊤))
  let K : Kernel X Y :=
    ⟨fun x => if m x = 0 ∨ m x = ⊤ then μ else normalize (ν x), by
      refine Measurable.ite hbad measurable_const (Measure.measurable_of_measurable_coe _ ?_)
      intro s hs
      change Measurable fun x => (m x)⁻¹ * ν x s
      exact hm.inv.mul (hν s hs)⟩
  refine ⟨K, ⟨fun x => ?_⟩, fun x h0 ht => ite_eq_right (not_or.mpr ⟨h0, ht⟩)⟩
  change IsProbabilityMeasure (if m x = 0 ∨ m x = ⊤ then μ else normalize (ν x))
  split
  · infer_instance
  · rename_i h
    exact isProbabilityMeasure_normalize (not_or.mp h).1 (not_or.mp h).2

end SigmaModel.TiltNoiseCoupling

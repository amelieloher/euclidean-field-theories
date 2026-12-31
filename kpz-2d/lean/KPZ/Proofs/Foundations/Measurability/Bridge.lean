module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Bridge.Law

/-!
# The bridges depend measurably on the end points

Section 8.2: "measurably in `x, y`". The map `(x, y, b) ↦ bridgePath s t x y b` is
measurable (its evaluations are), so `bridgeKernel` is a genuine kernel and its value at `(x, y)`
is `bridge s t x y`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace KPZ.Foundations.Measurability

/-- The affine bridge path is jointly measurable in the end points and the standard bridge. -/
theorem measurable_bridgePath (s t : ℝ) :
    Measurable fun p : (Plane × Plane) × C(unitInterval, Plane) =>
      bridgePath s t p.1.1 p.1.2 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  set θ : unitInterval := Set.projIcc 0 1 zero_le_one ((u - s) / (t - s)) with hθ
  have h1 : Measurable fun p : (Plane × Plane) × C(unitInterval, Plane) => p.1.1 :=
    measurable_fst.fst
  have h2 : Measurable fun p : (Plane × Plane) × C(unitInterval, Plane) => p.1.2 :=
    measurable_fst.snd
  have h3 : Measurable fun p : (Plane × Plane) × C(unitInterval, Plane) => p.2 θ :=
    (ContinuousMap.measurable_eval θ).comp measurable_snd
  exact (h1.add ((h2.sub h1).const_smul (θ : ℝ))).add (h3.const_smul (Real.sqrt (t - s)))

/-- The standard bridge is a probability measure. -/
instance isProbabilityMeasure_stdBridge : IsProbabilityMeasure KPZ.stdBridge :=
  (Foundations.stdBridge).isProbabilityMeasure

/-- The bridge kernel is a Markov kernel. -/
instance isMarkovKernel_bridgeKernel (s t : ℝ) : IsMarkovKernel (bridgeKernel s t) :=
  Kernel.IsMarkovKernel.map _ (measurable_bridgePath s t)

/-- `bridgeKernel s t (x, y) = bridge s t x y`. -/
theorem bridgeKernel_apply (s t : ℝ) (z : Plane × Plane) :
    bridgeKernel s t z = bridge s t z.1 z.2 := by
  obtain ⟨x, y⟩ := z
  have hm : Measurable fun p : (Plane × Plane) × C(unitInterval, Plane) =>
      bridgePath s t p.1.1 p.1.2 p.2 := measurable_bridgePath s t
  rw [bridgeKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm (measurable_prodMk_left),
    bridge]
  rfl

/-- Bridges are probability measures. -/
instance isProbabilityMeasure_bridge (s t : ℝ) (x y : Plane) : IsProbabilityMeasure (bridge s t x y) := by
  rw [← bridgeKernel_apply s t (x, y)]
  infer_instance

end KPZ.Foundations.Measurability

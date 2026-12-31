module

public import KPZ.Statements.Foundations.Bridge
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The joint law of the two halves of a bridge

For `s < r < t`, the pair of clamped paths `(X on [s,r], X on [r,t])` of a bridge from `(s,x)` to
`(t,y)` has the law of the mixture over the joining point `z` (with the density of `BridgeSplit`)
of the independent pair of bridges `(s,x) → (r,z)` and `(r,z) → (t,y)`.  The mixture is realised
as an image of `(density · volume) ⊗ stdBridge ⊗ stdBridge`.  Proved from `bridgeSplit` on
indicators of rectangles: rectangles of `Path × Path` form a π-system generating the product
σ-algebra.
-/

open MeasureTheory ProbabilityTheory KPZ
open scoped ENNReal

namespace KPZ.Foundations.FeynmanKac

/-- The density of the joining point. -/
@[expose] public noncomputable def joinDensity (s r t : ℝ) (x y z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (r - s) (z - x) * heatKernel (t - r) (y - z) /
    heatKernel (t - s) (y - x))

/-- The map from the joining point and two standard bridges to the pair of subbridges. -/
@[expose] public noncomputable def halves (s r t : ℝ) (x y : Plane)
    (p : Plane × (C(unitInterval, Plane) × C(unitInterval, Plane))) : Path × Path :=
  (bridgePath s r x p.1 p.2.1, bridgePath r t p.1 y p.2.2)

public theorem measurable_halves (s r t : ℝ) (x y : Plane) :
    Measurable (halves s r t x y) := by
  refine Measurable.prodMk ?_ ?_
  · exact (Measurability.measurable_bridgePath s r).comp
      ((measurable_const.prodMk measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · exact (Measurability.measurable_bridgePath r t).comp
      ((measurable_fst.prodMk measurable_const).prodMk (measurable_snd.comp measurable_snd))

public theorem measurable_joinDensity (s r t : ℝ) (x y : Plane) :
    Measurable (joinDensity s r t x y) := by
  unfold joinDensity heatKernel
  fun_prop

/-- The pair of clamped halves of a bridge is the mixture of pairs of independent bridges. -/
public theorem pair_law {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Plane) :
    (bridge s t x y).map (fun X => (Path.clamp s r X, Path.clamp r t X)) =
      (((volume : Measure Plane).withDensity (joinDensity s r t x y)).prod
        (stdBridge.prod stdBridge)).map (halves s r t x y) := by
  have hcl : Measurable fun X : Path => (Path.clamp s r X, Path.clamp r t X) :=
    (ContinuousMap.measurable_iff_eval.2 fun u =>
      ContinuousMap.measurable_eval (max s (min r u))).prodMk
      (ContinuousMap.measurable_iff_eval.2 fun u =>
        ContinuousMap.measurable_eval (max r (min t u)))
  have hh := measurable_halves s r t x y
  have hrect : ∀ A B : Set Path, MeasurableSet A → MeasurableSet B →
      (bridge s t x y).map (fun X => (Path.clamp s r X, Path.clamp r t X)) (A ×ˢ B) =
        (((volume : Measure Plane).withDensity (joinDensity s r t x y)).prod
          (stdBridge.prod stdBridge)).map (halves s r t x y) (A ×ˢ B) := by
    intro A B hA hB
    have hAB : MeasurableSet (A ×ˢ B) := hA.prod hB
    rw [Measure.map_apply hcl hAB, Measure.map_apply hh hAB]
    have hL : (bridge s t x y) ((fun X => (Path.clamp s r X, Path.clamp r t X)) ⁻¹' (A ×ˢ B)) =
        ∫⁻ X, A.indicator 1 (Path.clamp s r X) * B.indicator 1 (Path.clamp r t X)
          ∂bridge s t x y := by
      rw [← lintegral_indicator_one (hcl hAB)]
      refine lintegral_congr fun X => ?_
      by_cases h1 : Path.clamp s r X ∈ A <;> by_cases h2 : Path.clamp r t X ∈ B <;>
        simp [Set.indicator, h1, h2]
    rw [hL, bridgeSplit s r t hsr hrt x y (A.indicator 1) (B.indicator 1)
      (measurable_one.indicator hA) (measurable_one.indicator hB)]
    rw [Measure.prod_apply (hh hAB), lintegral_withDensity_eq_lintegral_mul _
      (measurable_joinDensity s r t x y) (measurable_measure_prodMk_left (hh hAB))]
    refine lintegral_congr fun z => ?_
    have hm₁ : Measurable (bridgePath s r x z) := (Measurability.measurable_bridgePath s r).comp
      ((measurable_const (a := (x, z))).prodMk measurable_id)
    have hm₂ : Measurable (bridgePath r t z y) := (Measurability.measurable_bridgePath r t).comp
      ((measurable_const (a := (z, y))).prodMk measurable_id)
    have hset : Prod.mk z ⁻¹' (halves s r t x y ⁻¹' A ×ˢ B) =
        (bridgePath s r x z ⁻¹' A) ×ˢ (bridgePath r t z y ⁻¹' B) := by
      ext b
      simp [halves]
    simp only [Pi.mul_apply, joinDensity]
    rw [hset, Measure.prod_prod, lintegral_indicator_one hA, lintegral_indicator_one hB]
    rw [bridge, bridge, Measure.map_apply hm₁ hA, Measure.map_apply hm₂ hB]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A B hA hB
  · simpa using hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ

end KPZ.Foundations.FeynmanKac

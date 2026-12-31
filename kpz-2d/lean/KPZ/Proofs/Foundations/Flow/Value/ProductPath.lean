module

public import KPZ.Proofs.Foundations.Flow.Value.Path
public import KPZ.Proofs.Foundations.Flow.Value.MildTest
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Products of the weighted path laws

The bridge mixture in the proof of Lemma 5.2 is used for every sampled
position. Product measures give the powers of the mass in the interpolation
test, and splitting the bridges transports a later test to the active endpoint.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.Value

open FeynmanKac

variable {n : ℕ}

private def productBridgePath (S : ℝ) (x : Plane)
    (p : (Fin n → Plane) × (Fin n → C(unitInterval, Plane))) : Fin n → Path :=
  fun i => bridgePath 0 S (p.1 i) x (p.2 i)

private theorem measurable_productBridgePath (S : ℝ) (x : Plane) :
    Measurable (productBridgePath (n := n) S x) := by
  apply Measurable.of_eval
  intro i
  exact (Measurability.measurable_bridgePath 0 S).comp
    (f := fun p : (Fin n → Plane) × (Fin n → C(unitInterval, Plane)) =>
      ((p.1 i, x), p.2 i))
    ((((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

theorem lintegral_endpointBridge_pi (S : ℝ) (h : Height) (x : Plane)
    [IsProbabilityMeasure (maximiser S h x)]
    {F : (Fin n → Path) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F X ∂(Measure.pi fun _ : Fin n => endpointBridge S h x) =
      ∫⁻ z, ∫⁻ X, F X ∂(Measure.pi fun i => bridge 0 S (z i) x)
        ∂(Measure.pi fun _ : Fin n => maximiser S h x) := by
  let m := maximiser S h x
  let B := productBridgePath (n := n) S x
  have hB := measurable_productBridgePath (n := n) S x
  have hprob : IsProbabilityMeasure (endpointBridge S h x) := by
    constructor
    rw [endpointBridge, Measure.bind_apply MeasurableSet.univ]
    · simp
    · exact Kernel.aemeasurable _
  have hLaw :
      Measure.pi (fun _ : Fin n => endpointBridge S h x) =
        ((Measure.pi fun _ : Fin n => m).prod (Measure.pi fun _ : Fin n => stdBridge)).map B := by
    apply Measure.pi_eq
    intro A hA
    have hset : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
    rw [Measure.map_apply hB hset, Measure.prod_apply (hB hset)]
    change (∫⁻ z, (Measure.pi fun _ : Fin n => stdBridge)
      (Set.univ.pi fun i => (bridgePath 0 S (z i) x) ⁻¹' A i) ∂Measure.pi (fun _ : Fin n => m)) = _
    simp_rw [Measure.pi_pi]
    have hm (i : Fin n) : Measurable
        (fun z : Plane => stdBridge ((bridgePath 0 S z x) ⁻¹' A i)) :=
      measurable_measure_prodMk_left (show MeasurableSet
        ((fun p : Plane × C(unitInterval, Plane) => bridgePath 0 S p.1 x p.2) ⁻¹' A i) from
        ((Measurability.measurable_bridgePath 0 S).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) (hA i))
    rw [lintegral_fin_prod (μ := fun _ => m) _ hm]
    apply Finset.prod_congr rfl
    intro i _
    rw [endpointBridge, Measure.bind_apply (hA i) (Kernel.aemeasurable _)]
    apply lintegral_congr
    intro z
    rw [Kernel.comap_apply, Measurability.bridgeKernel_apply, bridge,
      Measure.map_apply]
    · exact (Measurability.measurable_bridgePath 0 S).comp measurable_prodMk_left
    · exact hA i
  rw [hLaw, lintegral_map hF hB, lintegral_prod (fun p => F (B p)) (hF.comp hB).aemeasurable]
  exact lintegral_congr fun z =>
    (lintegral_pi_bridge 0 S z (fun _ => x) hF).symm

theorem lintegral_weightedEndpoint_pi (μ : Measure Path) [IsFiniteMeasure μ]
    {W : Path → ℝ≥0∞} (hW : Measurable W) {t : ℝ} {ν : Measure Plane} [IsFiniteMeasure ν]
    (hmap : (μ.withDensity W).map (fun X => X t) = ν)
    {F : (Fin n → Plane) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F (evalPositions t X) * (∏ i, W (X i)) ∂Measure.pi (fun _ : Fin n => μ) =
      ∫⁻ z, F z ∂Measure.pi (fun _ : Fin n => ν) := by
  let E (X : Path) := X t
  have he : Measurable E := ContinuousMap.measurable_eval t
  have hWfin : IsFiniteMeasure (μ.withDensity W) := by
    constructor
    calc
      _ = ((μ.withDensity W).map E) univ := by rw [Measure.map_apply he MeasurableSet.univ, preimage_univ]
      _ = ν univ := congrArg (fun m : Measure Plane => m univ) hmap
      _ < ⊤ := measure_lt_top _ _
  have hD : Measurable (fun X : Fin n → Path => ∏ i, W (X i)) :=
    Finset.measurable_prod _ fun i _ => hW.comp (measurable_pi_apply i)
  have heq : (Measure.pi fun _ : Fin n => μ.withDensity W).map (evalPositions t) =
      Measure.pi (fun _ : Fin n => ν) := by
    change (Measure.pi fun _ : Fin n => μ.withDensity W).map (fun X i => E (X i)) = _
    rw [Measure.pi_map_pi (fun _ => he.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => hmap)
  rw [← heq, lintegral_map hF (measurable_evalPositions t),
    LocalTest.pi_withDensity _ _ (fun _ => hW),
    lintegral_withDensity_eq_lintegral_mul _ hD (g := fun X => F (evalPositions t X))
      (hF.comp (measurable_evalPositions t))]
  apply lintegral_congr
  intro X
  exact mul_comm _ _

end KPZ.Foundations.Value

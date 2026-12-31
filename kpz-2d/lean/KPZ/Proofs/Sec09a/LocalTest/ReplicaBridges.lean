module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Sec09a.LocalTest.TwoCuts
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bridge mixtures in the mixed test moments

In Step 2 of the proof of Lemma 9.10, first integrate the bridge ends, then the
independent bridges inside the test interval. The two exterior Gaussian factors come
from disintegrating the original bridge at the two test times.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace KPZ.LocalTest

open Foundations.Measurability

/-- A deterministic mixture of free bridges, realized by its random ends and an independent
standard bridge. -/
@[expose] public noncomputable def bridgeMixture (s t : ℝ) (ν : Measure (Plane × Plane)) :
    Measure Path :=
  (ν.prod stdBridge).map (fun p => bridgePath s t p.1.1 p.1.2 p.2)

private theorem measurable_bridge_constructor (s t : ℝ) :
    Measurable (fun p : (Plane × Plane) × C(I, Plane) => bridgePath s t p.1.1 p.1.2 p.2) :=
  measurable_bridgePath s t

public instance bridgeMixture_isFiniteMeasure (s t : ℝ) (ν : Measure (Plane × Plane))
    [IsFiniteMeasure ν] : IsFiniteMeasure (bridgeMixture s t ν) :=
  (ν.prod stdBridge).isFiniteMeasure_map _

/-- Integrating a path observable against a deterministic bridge mixture. -/
public theorem lintegral_bridgeMixture (s t : ℝ) (ν : Measure (Plane × Plane))
    [SigmaFinite ν] {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F X ∂bridgeMixture s t ν) = ∫⁻ z, ∫⁻ X, F X ∂bridge s t z.1 z.2 ∂ν := by
  let B := fun p : (Plane × Plane) × C(I, Plane) => bridgePath s t p.1.1 p.1.2 p.2
  have hB : Measurable B := measurable_bridge_constructor s t
  have hFB : Measurable (fun p => F (B p)) := hF.comp hB
  rw [bridgeMixture, lintegral_map hF hB, lintegral_prod _ hFB.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hBz : Measurable (bridgePath s t z.1 z.2) :=
    hB.comp measurable_prodMk_left
  rw [bridge, lintegral_map hF hBz]

/-- All the replica end positions can be integrated first. -/
public theorem lintegral_pi_bridgeMixture {n : ℕ} (s t : ℝ)
    (ν : Fin n → Measure (Plane × Plane)) [∀ i, IsFiniteMeasure (ν i)]
    {F : (Fin n → Path) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F X ∂Measure.pi (fun i => bridgeMixture s t (ν i))) =
      ∫⁻ z, (∫⁻ X, F X ∂Measure.pi (fun i => bridge s t (z i).1 (z i).2)) ∂Measure.pi ν := by
  let B := fun p : (Plane × Plane) × C(I, Plane) => bridgePath s t p.1.1 p.1.2 p.2
  have hB : Measurable B := measurable_bridge_constructor s t
  have hBB : Measurable (fun p : Fin n → (Plane × Plane) × C(I, Plane) => fun i => B (p i)) :=
    Measurable.of_eval fun i => hB.comp (measurable_pi_apply i)
  let G := fun p : (Fin n → (Plane × Plane)) × (Fin n → C(I, Plane)) =>
    F (fun i => B (p.1 i, p.2 i))
  have hG : Measurable G :=
    hF.comp (Measurable.of_eval (fun i => hB.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))))
  have hm := measurePreserving_arrowProdEquivProdArrow (Plane × Plane) (C(I, Plane)) (Fin n)
    ν (fun _ => stdBridge)
  have he : (∫⁻ p, F (fun i => B (p i)) ∂Measure.pi (fun i => (ν i).prod stdBridge)) =
      ∫⁻ p, G p ∂(Measure.pi ν).prod (Measure.pi (fun _ : Fin n => stdBridge)) :=
    hm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) G
  have hmap : (Measure.pi (fun i => bridgeMixture s t (ν i))) =
      (Measure.pi (fun i => (ν i).prod stdBridge)).map (fun p i => B (p i)) :=
    (Measure.pi_map_pi fun _ => hB.aemeasurable).symm
  rw [hmap, lintegral_map hF hBB, he, lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact (Foundations.FeynmanKac.lintegral_pi_bridge s t
    (fun i => (z i).1) (fun i => (z i).2) hF).symm

/-- The density of the two test endpoints in the original free bridge. -/
@[expose] public noncomputable def middleEndsDensity (s a b t : ℝ) (x y : Plane)
    (z : Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (a - s) (z.1 - x) * heatKernel (b - a) (z.2 - z.1) *
    heatKernel (t - b) (y - z.2) / heatKernel (t - s) (y - x))

public theorem measurable_middleEndsDensity (s a b t : ℝ) (x y : Plane) :
    Measurable (middleEndsDensity s a b t x y) := by
  unfold middleEndsDensity heatKernel
  fun_prop

private theorem lintegral_finTwoArrow (G : Plane × Plane → ℝ≥0∞) :
    (∫⁻ z : Fin 2 → Plane, G (z 0, z 1)) = ∫⁻ z, G z :=
  (volume_preserving_finTwoArrow Plane).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) G

private theorem lintegral_middle_eq (s a b t : ℝ) (hsa : s < a) (hab : a < b)
    (hbt : b < t) (x y : Plane) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F (Path.clamp a b X) ∂bridge s t x y) =
      ∫⁻ z : Plane × Plane, middleEndsDensity s a b t x y z *
        (∫⁻ X, F X ∂bridge a b z.1 z.2) := by
  let G := fun z : Plane × Plane => middleEndsDensity s a b t x y z * (∫⁻ X, F X ∂bridge a b z.1 z.2)
  have he := twoCut_integral s a b t hsa hab hbt x y 1 F 1 measurable_const hF measurable_const
    1 measurable_const
  have he' : (∫⁻ X, F (Path.clamp a b X) ∂bridge s t x y) =
      ∫⁻ z : Fin 2 → Plane, G (z 0, z 1) := by
    simpa only [Pi.one_apply, one_mul, lintegral_one, measure_univ, mul_one, G, middleEndsDensity] using he
  exact he'.trans (lintegral_finTwoArrow G)

private theorem lintegral_density_bridgeMixture (a b : ℝ) {p : Plane × Plane → ℝ≥0∞}
    (hp : Measurable p) (hpt : ∀ z, p z ≠ ⊤) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F X ∂bridgeMixture a b (volume.withDensity p)) =
      ∫⁻ z : Plane × Plane, p z * (∫⁻ X, F X ∂bridge a b z.1 z.2) := by
  have : SigmaFinite (volume.withDensity p) := MeasureTheory.SigmaFinite.withDensity_of_ne_top' hpt
  have hG : Measurable (fun z : Plane × Plane => ∫⁻ X, F X ∂bridge a b z.1 z.2) := by
    simpa only [bridgeKernel_apply] using Measurable.lintegral_kernel (κ := bridgeKernel a b) hF
  rw [lintegral_bridgeMixture a b _ hF, lintegral_withDensity_eq_lintegral_mul _ hp hG]
  rfl

/-- The subbridge used by the original path in the test. Its mixing measure is the
free density of the two test endpoints in the original bridge. -/
public theorem map_middle_eq_bridgeMixture (s a b t : ℝ) (hsa : s < a) (hab : a < b) (hbt : b < t)
    (x y : Plane) :
    (bridge s t x y).map (Path.clamp a b) = bridgeMixture a b
      (volume.withDensity (middleEndsDensity s a b t x y)) := by
  have hm : Measurable (Path.clamp a b) :=
    ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval (max a (min b u))
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hm]
  exact (lintegral_middle_eq s a b t hsa hab hbt x y hF).trans
    (lintegral_density_bridgeMixture a b (measurable_middleEndsDensity s a b t x y)
      (fun _ => ENNReal.ofReal_ne_top) hF).symm

/-- The two cut positions under a free bridge have total probability one. -/
public theorem isProbabilityMeasure_middleEnds (s a b t : ℝ) (hsa : s < a) (hab : a < b)
    (hbt : b < t) (x y : Plane) :
    IsProbabilityMeasure (volume.withDensity (middleEndsDensity s a b t x y)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := lintegral_middle_eq s a b t hsa hab hbt x y (F := 1) measurable_const
  simpa only [Pi.one_apply, lintegral_one, measure_univ, mul_one] using h.symm

end KPZ.LocalTest

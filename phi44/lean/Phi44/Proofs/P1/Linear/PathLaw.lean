module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Laws on the space of continuous tested paths

Finite collections of evaluations determine the law in the compact-open
path space used at paper line 210.
-/

open MeasureTheory MeasurableSpace Set
open scoped NNReal

namespace Phi44.Proofs.Linear

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {n : ℕ}

private theorem toPath_eval_ae {X : ℝ≥0 → Ω → Fin n → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (t : ℝ≥0) :
    (fun ω => (show C(ℝ≥0, Fin n → ℝ) from toPath (fun s => X s ω)) t) =ᵐ[P] X t := by
  filter_upwards [hc] with ω hω
  unfold toPath
  erw [dite_eq_left hω]
  rfl

/-- Almost-sure continuity and measurable evaluations give a measurable path up to a null set. -/
public theorem aemeasurable_toPath {X : ℝ≥0 → Ω → Fin n → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hm : ∀ t, AEMeasurable (X t) P) :
    AEMeasurable (fun ω => toPath (fun t => X t ω)) P := by
  change AEMeasurable (β := C(ℝ≥0, Fin n → ℝ)) _ P
  apply NullMeasurable.aemeasurable
  change Measurable (α := NullMeasurableSpace Ω P) (β := C(ℝ≥0, Fin n → ℝ))
    (fun ω => toPath (fun t => X t ω))
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((hm t).nullMeasurable.congr (toPath_eval_ae hc t).symm).measurable'

private theorem pathMeasure_eq_of_map_coe
    {μ ν : Measure C(ℝ≥0, Fin n → ℝ)}
    (h : μ.map ((↑) : C(ℝ≥0, Fin n → ℝ) → ℝ≥0 → Fin n → ℝ) =
      ν.map ((↑) : C(ℝ≥0, Fin n → ℝ) → ℝ≥0 → Fin n → ℝ)) :
    μ = ν := by
  let e : C(ℝ≥0, Fin n → ℝ) → ℝ≥0 → Fin n → ℝ := (↑)
  have he : Measurable e := .of_eval ContinuousMap.measurable_eval
  have heq : MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → Fin n → ℝ)) =
      (inferInstance : MeasurableSpace C(ℝ≥0, Fin n → ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change MeasurableSpace.comap e MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, comap_iSup]
    simp only [comap_comp, e, Function.comp_def]
  apply Measure.ext
  intro s hs
  have hs' : @MeasurableSet _ (MeasurableSpace.comap e inferInstance) s := heq ▸ hs
  obtain ⟨u, hu, rfl⟩ := measurableSet_comap.mp hs'
  rw [← Measure.map_apply he hu, ← Measure.map_apply he hu, h]

/-- Equality of finite-dimensional evaluation laws determines the law of the continuous path. -/
public theorem map_toPath_eq_of_finite [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → Fin n → ℝ} {Y : ℝ≥0 → Ω' → Fin n → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hmX : ∀ t, AEMeasurable (X t) P) (hmY : ∀ t, AEMeasurable (Y t) Q)
    (hfin : ∀ I : Finset ℝ≥0, P.map (fun ω (t : I) => X t ω) =
      Q.map (fun ω (t : I) => Y t ω)) :
    P.map (fun ω => toPath (fun t => X t ω)) = Q.map (fun ω => toPath (fun t => Y t ω)) := by
  let x (ω : Ω) : C(ℝ≥0, Fin n → ℝ) := toPath (fun t => X t ω)
  let y (ω : Ω') : C(ℝ≥0, Fin n → ℝ) := toPath (fun t => Y t ω)
  let e : C(ℝ≥0, Fin n → ℝ) → ℝ≥0 → Fin n → ℝ := (↑)
  let μ (I : Finset ℝ≥0) := P.map (fun ω (t : I) => X t ω)
  have he : Measurable e := .of_eval ContinuousMap.measurable_eval
  have hx : AEMeasurable x P := aemeasurable_toPath hX hmX
  have hy : AEMeasurable y Q := aemeasurable_toPath hY hmY
  have (I : Finset ℝ≥0) : IsProbabilityMeasure (μ I) :=
    (Measure.isProbabilityMeasure_map_iff (.of_eval fun t : I => hmX t)).2 inferInstance
  change P.map x = Q.map y
  apply pathMeasure_eq_of_map_coe
  apply IsProjectiveLimit.unique (P := μ)
  · intro I
    have hr : Measurable (I.restrict (π := fun _ => Fin n → ℝ)) :=
      .of_eval (fun _ => measurable_pi_apply _)
    rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hx,
      AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (he.comp_aemeasurable hx)]
    apply Measure.map_congr
    filter_upwards [hX] with ω hω
    funext t
    change x ω t = X t ω
    unfold x toPath
    erw [dite_eq_left hω]
    rfl
  · intro I
    have hr : Measurable (I.restrict (π := fun _ => Fin n → ℝ)) :=
      .of_eval (fun _ => measurable_pi_apply _)
    rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hy,
      AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (he.comp_aemeasurable hy)]
    change Q.map _ = P.map (fun ω (t : I) => X t ω)
    rw [hfin I]
    apply Measure.map_congr
    filter_upwards [hY] with ω hω
    funext t
    change y ω t = Y t ω
    unfold y toPath
    erw [dite_eq_left hω]
    rfl

end Phi44.Proofs.Linear

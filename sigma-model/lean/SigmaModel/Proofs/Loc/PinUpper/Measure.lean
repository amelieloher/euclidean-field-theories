module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Chart
import all SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure

/-! Nonnegative measurable pin and graph chart integration for LocPinUpper (L3157–L3163).
The change of measure follows this repository's Drift/TorusIntegrals/PinnedMeasure.lean. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.LocPinUpperAux

open DriftTorus

/-- Rotation invariant nonnegative measurable functions can be integrated at any pin. -/
theorem lintegral_pin {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 0 < n) (o : X) (e : Sph n)
    {f : Config X n → ℝ≥0∞} (hf : Measurable f)
    (hr : ∀ g q, f (rotConfig g q) = f q) :
    (∫⁻ q, f q ∂productUnif X n) =
      ∫⁻ q, f (insertPin o e q) ∂productUnif (FreeSites o) n := by
  let := isProbabilityMeasure_sphUnif hn
  let D := {x : X // ¬ x ≠ o}
  let z : D := ⟨o, by simp⟩
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => Sph n) (fun x => x ≠ o)
  let P := productUnif (FreeSites o) n
  let Q := productUnif D n
  have hE : MeasurePreserving E.symm (P.prod Q) (productUnif X n) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : X => sphUnif n) (fun x => x ≠ o)).symm _
  let : IsProbabilityMeasure P := by unfold P productUnif; infer_instance
  let : IsProbabilityMeasure Q := by unfold Q productUnif; infer_instance
  rw [← hE.lintegral_comp hf]
  change (∫⁻ x, (f ∘ E.symm) x ∂P.prod Q) = _
  rw [lintegral_prod_symm _ (hf.comp E.symm.measurable).aemeasurable]
  have he (q : Config (FreeSites o) n) (v : Config D n) :
      E.symm (q,v) = insertPin o (v z) q := by
    funext x
    by_cases h : x ≠ o
    · simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, insertPin, h]
    · have hx : x = o := by simpa using h
      subst x
      simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, insertPin, z]
  have hconst (v : Config D n) :
      (∫⁻ q, f (insertPin o (v z) q) ∂P) = ∫⁻ q, f (insertPin o e q) ∂P := by
    let g := (ℝ ∙ ((e : Amb n) - (v z : Amb n)))ᗮ.reflection
    have hg : rotSpin g e = v z := by
      apply Subtype.ext
      exact Submodule.reflection_sub (by simp)
    have hp := product_rotate_preserving (X := FreeSites o) g
    let j := fun q : Config (FreeSites o) n => f (insertPin o (v z) q)
    have hj : Measurable j := hf.comp (continuous_insertPin o (v z)).measurable
    change (∫⁻ q, j q ∂P) = _
    rw [← hp.lintegral_comp hj]
    apply lintegral_congr
    intro q
    change f (insertPin o (v z) (rotConfig g q)) = _
    rw [← hg, insertPin_rotate, hr]
  simp only [Function.comp_apply, he]
  rw [lintegral_congr hconst, lintegral_const, measure_univ, mul_one]

/-- Product graph integration for nonnegative measurable tests supported in the hemisphere. -/
theorem lintegral_graph_chart {ι : Type} [Fintype ι] {n : ℕ} (hn : 0 < n) (e : Sph n)
    {f : (ι → Amb n) → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ q : Config ι n, (∃ i, inner ℝ (e : Amb n) (q i : Amb n) ≤ 0) →
      f (fun i => (q i : Amb n)) = 0) :
    (∫⁻ q, f (fun i => (q i : Amb n)) ∂productUnif ι n) =
      ENNReal.ofReal (chartMass ι n) * ∫⁻ z : (ι → Bg.SpinTangent e),
        ENNReal.ofReal (∏ i, chartDensity e (z i)) * f (fun i => Bg.spinGraphChart e (z i)) := by
  classical
  let H := univ.pi (fun _ : ι => {q : Sph n | 0 < inner ℝ (e : Amb n) (q : Amb n)})
  let ω := ((volume : Measure (Amb n)).toSphere univ)⁻¹
  let d (z : Bg.SpinTangent e) := ω * ENNReal.ofReal (chartDensity e z)
  let m := (volume : Measure (Bg.SpinTangent e))
  have hm : Measurable d := measurable_const.mul (measurable_chartDensity e).ennreal_ofReal
  have hd : IsFiniteMeasure (m.withDensity d) := by
    have he := Bg.SphereGraphArea.map_restrict_graph e
    rw [one_site_density] at he
    refine ⟨?_⟩
    let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
    have hleft := measure_lt_top
      ((sphUnif n).restrict {q : Sph n | 0 < inner ℝ (e : Amb n) (q : Amb n)}) univ
    rw [← preimage_univ (f := (Subtype.val : Sph n → Amb n)),
      ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, he,
      Measure.map_apply (Bg.SphereGraphArea.continuous_spinGraphChart e).measurable
      MeasurableSet.univ, preimage_univ] at hleft
    exact hleft
  have he := Bg.SphereGraphChart.proof n (fun _ : ι => e)
  change ((productUnif ι n).restrict H).map (fun q i => (q i : Amb n)) =
    (Measure.pi fun _ : ι => _).map (fun z i => Bg.spinGraphChart e (z i)) at he
  simp_rw [one_site_density] at he
  rw [pi_density m d hm, ← volume_pi] at he
  have hH : MeasurableSet H := by
    exact MeasurableSet.pi countable_univ fun _ _ =>
      (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hcoe : Measurable (fun (q : Config ι n) i => (q i : Amb n)) :=
    Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hg : Measurable (fun (z : ι → Bg.SpinTangent e) i => Bg.spinGraphChart e (z i)) :=
    Measurable.of_eval fun i => (Bg.SphereGraphArea.continuous_spinGraphChart e).measurable.comp
      (measurable_pi_apply i)
  have hme : Measurable (fun z : ι → Bg.SpinTangent e => ∏ i, d (z i)) :=
    Finset.measurable_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
  calc
    _ = ∫⁻ q in H, f (fun i => (q i : Amb n)) ∂productUnif ι n := by
      rw [← lintegral_indicator hH]
      apply lintegral_congr
      intro q
      by_cases h : q ∈ H
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        apply hs
        simpa [H, mem_pi, not_forall, not_lt] using h
    _ = ∫⁻ z : ι → Bg.SpinTangent e,
        f (fun i => Bg.spinGraphChart e (z i)) ∂volume.withDensity (fun z => ∏ i, d (z i)) := by
      rw [← lintegral_map hf hcoe, he, lintegral_map hf hg]
    _ = _ := by
      have hf' : Measurable (fun z : ι → Bg.SpinTangent e =>
          f (fun i => Bg.spinGraphChart e (z i))) := hf.comp hg
      rw [lintegral_withDensity_eq_lintegral_mul _ hme hf', ← lintegral_const_mul]
      · apply lintegral_congr
        intro z
        simp only [Pi.mul_apply, d, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, chartMass, ω, ENNReal.ofReal_pow (by positivity : 0 ≤ ω.toReal),
          ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (sphere_measure_ne_zero hn)),
          ENNReal.ofReal_prod_of_nonneg (fun i _ => chartDensity_nonneg e (z i)), mul_assoc]
      · exact (Finset.measurable_prod _ (fun i _ =>
          (measurable_chartDensity e).comp (measurable_pi_apply i))).ennreal_ofReal.mul
          (hf.comp hg)

end SigmaModel.LocPinUpperAux

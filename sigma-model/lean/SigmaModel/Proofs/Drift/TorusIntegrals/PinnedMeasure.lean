module

public import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart
public import SigmaModel.Proofs.Bg.Sphere.Polar.Caps
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Pinned product area for `DriftTorusIntegrals`

Pinning by rotation invariance and the graph chart change of measure in
L2458–L2463. The finite-product Tonelli argument adapts mathlib4
`Mathlib/MeasureTheory/Integral/Pi.lean` (Apache-2.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.DriftTorus

noncomputable section

variable {X : Type} {n : ℕ}

abbrev FreeSites (o : X) := {x : X // x ≠ o}

abbrev PinnedField (o : X) (e : Sph n) := FreeSites o → Bg.SpinTangent e

/-- Insert the prescribed spin into the free product configuration. -/
@[expose] def insertPin [DecidableEq X] (o : X) (e : Sph n) (q : Config (FreeSites o) n) :
    Config X n :=
  fun x => if h : x ≠ o then q ⟨x,h⟩ else e

theorem continuous_insertPin [DecidableEq X] (o : X) (e : Sph n) :
    Continuous (insertPin o e) := by
  refine continuous_pi fun x => ?_
  by_cases h : x ≠ o
  · simpa [insertPin, h] using (continuous_apply (⟨x,h⟩ : FreeSites o) :
      Continuous (fun q : Config (FreeSites o) n => q ⟨x,h⟩))
  · simpa only [insertPin, dite_eq_right h] using (continuous_const (y := e))

theorem insertPin_rotate [DecidableEq X] (o : X) (e : Sph n)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (FreeSites o) n) :
    insertPin o (rotSpin g e) (rotConfig g q) = rotConfig g (insertPin o e q) := by
  funext x
  by_cases h : x ≠ o <;> simp [insertPin, h, rotConfig]

private theorem product_rotate_preserving [Fintype X] (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (rotConfig (ι := X) g) (productUnif X n) (productUnif X n) := by
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  exact MeasureTheory.measurePreserving_pi _ _
    (fun _ => Bg.SphereUniform.proof n g)

theorem integral_pin [Fintype X] [DecidableEq X] (hn : 0 < n) (o : X) (e : Sph n)
    {f : Config X n → ℝ} (hf : Continuous f)
    (hr : ∀ g q, f (rotConfig g q) = f q) :
    (∫ q, f q ∂productUnif X n) =
      ∫ q, f (insertPin o e q) ∂productUnif (FreeSites o) n := by
  let := isProbabilityMeasure_sphUnif hn
  let D := {x : X // ¬ x ≠ o}
  let z : D := ⟨o, by simp⟩
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => Sph n) (fun x => x ≠ o)
  let P := productUnif (FreeSites o) n
  let Q := productUnif D n
  have hE : MeasurePreserving E.symm (P.prod Q) (productUnif X n) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : X => sphUnif n) (fun x => x ≠ o)).symm _
  let : IsProbabilityMeasure (productUnif X n) := by unfold productUnif; infer_instance
  have hi := hf.integrable_of_hasCompactSupport (μ := productUnif X n)
    (HasCompactSupport.of_compactSpace _)
  let : IsProbabilityMeasure P := by unfold P productUnif; infer_instance
  let : IsProbabilityMeasure Q := by unfold Q productUnif; infer_instance
  have hh := hE.integrable_comp_emb E.symm.measurableEmbedding |>.mpr hi
  rw [← hE.integral_comp E.symm.measurableEmbedding f]
  change (∫ x, (f ∘ E.symm) x ∂P.prod Q) = _
  rw [integral_prod_symm (f ∘ E.symm) hh]
  have he (q : Config (FreeSites o) n) (v : Config D n) :
      E.symm (q,v) = insertPin o (v z) q := by
    funext x
    by_cases h : x ≠ o
    · simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, insertPin, h]
    · have hx : x = o := by simpa using h
      subst x
      simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, insertPin, z]
  have hconst (v : Config D n) :
      (∫ q, f (insertPin o (v z) q) ∂P) = ∫ q, f (insertPin o e q) ∂P := by
    let g := (ℝ ∙ ((e : Amb n) - (v z : Amb n)))ᗮ.reflection
    have hg : rotSpin g e = v z := by
      apply Subtype.ext
      exact Submodule.reflection_sub (by simp)
    have hp : Measure.map (rotConfig g) P = P :=
      (product_rotate_preserving (X := FreeSites o) g).map_eq
    have hme := (product_rotate_preserving (X := FreeSites o) g).measurable
    let j := fun q : Config (FreeSites o) n => f (insertPin o (v z) q)
    change (∫ q, j q ∂P) = _
    have hj : Continuous j := hf.comp (continuous_insertPin o (v z))
    rw [← (show (∫ q, j q ∂Measure.map (rotConfig g) P) = ∫ q, j q ∂P by rw [hp]),
      integral_map hme.aemeasurable hj.aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      change f (insertPin o (v z) (rotConfig g q)) = _
      rw [← hg, insertPin_rotate, hr]
  simp only [Function.comp_apply, he]
  rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const]
  simp [Measure.real, P]

/-- The inverse surface area, raised to the number of free sites. -/
def chartMass (ι : Type) [Fintype ι] (n : ℕ) : ℝ :=
  (((volume : Measure (Amb n)).toSphere Set.univ)⁻¹).toReal ^ Fintype.card ι

theorem chartMass_pos (ι : Type) [Fintype ι] {n : ℕ} (hn : 0 < n) :
    0 < chartMass ι n := by
  unfold chartMass
  rw [ENNReal.toReal_inv]
  have h := ENNReal.toReal_pos (sphere_measure_ne_zero hn) (measure_ne_top _ _)
  exact pow_pos (inv_pos.mpr h) _

/-- The one-site chart density, extended by zero off the chart ball. -/
@[expose] def chartDensity {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e) : ℝ :=
  if ‖z‖ < 1 then (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ else 0

private theorem chartDensity_nonneg (e : Sph n) (z : Bg.SpinTangent e) :
    0 ≤ chartDensity e z := by
  unfold chartDensity
  split <;> positivity

private theorem measurable_chartDensity (e : Sph n) : Measurable (chartDensity e) := by
  unfold chartDensity
  exact Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
    (by fun_prop) measurable_const

private theorem lintegral_fin_prod {E : Type} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (k : ℕ) (f : Fin k → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin k → E, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
    have hm : Measurable (fun x : Fin (k + 1) → E => ∏ i, f i (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
    rw [← hp.map_eq, lintegral_map hm hp.measurable]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have hg : Measurable (fun a : Fin k → E => ∏ i, f i.succ (a i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      ih (fun i => f i.succ) (fun i => hf i.succ)]

private theorem lintegral_fintype_prod {ι E : Type} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (f : ι → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → E, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  let e := (Fintype.equivFin ι).symm
  have hp := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have hm : Measurable (fun x : ι → E => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
  rw [← hp.map_eq, lintegral_map hm hp.measurable]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod μ _ (f ∘ e) (fun i => hf (e i))

private theorem pi_density {ι E : Type} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (d : E → ℝ≥0∞) (hd : Measurable d)
    [IsFiniteMeasure (μ.withDensity d)] :
    (Measure.pi fun _ : ι => μ.withDensity d) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x => ∏ i, d (x i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hms := MeasurableSet.pi countable_univ fun i _ => hs i
  rw [withDensity_apply _ hms, ← lintegral_indicator hms]
  have he (x : ι → E) : (univ.pi s).indicator (fun x => ∏ i, d (x i)) x =
      ∏ i, (s i).indicator d (x i) := by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [he, withDensity_apply _ (hs _)]
  rw [lintegral_fintype_prod μ _ (fun i => hd.indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ => lintegral_indicator (hs i) d

private theorem one_site_density {n : ℕ} (e : Sph n) :
    let ω := ((volume : Measure (Amb n)).toSphere univ)⁻¹
    let m := (volume : Measure (Bg.SpinTangent e))
    (m.restrict (Metric.ball 0 1)).withDensity
      (fun z => ω * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) =
    m.withDensity (fun z => ω * ENNReal.ofReal (chartDensity e z)) := by
  intro ω m
  rw [← withDensity_indicator (Metric.isOpen_ball.measurableSet)]
  congr 1
  funext z
  by_cases hz : ‖z‖ < 1
  · have h : z ∈ Metric.ball 0 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    simp only [chartDensity, hz, ite_true, indicator_of_mem h]
  · have h : z ∉ Metric.ball 0 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    simp only [chartDensity, hz, ite_false, indicator_of_notMem h, ENNReal.ofReal_zero, mul_zero]

/-- Product hemisphere integration with a test on ambient coordinates. -/
theorem integral_graph_chart {ι : Type} [Fintype ι] {n : ℕ} (hn : 0 < n) (e : Sph n)
    {f : (ι → Amb n) → ℝ} (hf : Continuous f)
    (hs : ∀ q : Config ι n, (∃ i, inner ℝ (e : Amb n) (q i : Amb n) ≤ 0) →
      f (fun i => (q i : Amb n)) = 0) :
    (∫ q, f (fun i => (q i : Amb n)) ∂productUnif ι n) =
      chartMass ι n * ∫ z : (ι → Bg.SpinTangent e),
        (∏ i, chartDensity e (z i)) * f (fun i => Bg.spinGraphChart e (z i)) := by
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
  calc
    _ = ∫ q in H, f (fun i => (q i : Amb n)) ∂productUnif ι n := by
      rw [← integral_indicator hH]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      by_cases h : q ∈ H
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        apply hs
        simpa [H, mem_pi, not_forall, not_lt] using h
    _ = ∫ z : ι → Bg.SpinTangent e,
        f (fun i => Bg.spinGraphChart e (z i)) ∂volume.withDensity (fun z => ∏ i, d (z i)) := by
      have hcoe : Measurable (fun (q : Config ι n) i => (q i : Amb n)) :=
        Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
      have hg : Measurable (fun (z : ι → Bg.SpinTangent e) i => Bg.spinGraphChart e (z i)) :=
        Measurable.of_eval fun i => (Bg.SphereGraphArea.continuous_spinGraphChart e).measurable.comp
          (measurable_pi_apply i)
      rw [← integral_map hcoe.aemeasurable hf.aestronglyMeasurable, he,
        integral_map hg.aemeasurable hf.aestronglyMeasurable]
    _ = _ := by
      have hme : Measurable (fun z : ι → Bg.SpinTangent e => ∏ i, d (z i)) :=
        Finset.measurable_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
      have hlt (z : ι → Bg.SpinTangent e) : (∏ i, d (z i)) < ∞ :=
        lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top (fun i _ => ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.mpr (sphere_measure_ne_zero hn)) ENNReal.ofReal_ne_top))
      rw [integral_withDensity_eq_integral_toReal_smul hme
        (Filter.Eventually.of_forall hlt), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul, d, Finset.prod_mul_distrib, ENNReal.toReal_mul,
        ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow, chartMass, ω,
        ENNReal.toReal_ofReal (chartDensity_nonneg e _), mul_assoc]

end

end SigmaModel.DriftTorus

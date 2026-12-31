module

public import KPZ.Statements.Foundations.SmoothedHeight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Measurability of the smoothed height and its maximiser

We use the densities in Section 2.1 against the fixed planar volume measure.
The two integrations for the pairing in Section 2 can then be treated as
parametric integrals against volume, including inputs with infinite tilted mass.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Convolution

namespace KPZ.Foundations

private abbrev HeightCentre := (ℝ × Height) × Plane

private theorem measurable_height_eval : Measurable (fun p : Height × Plane => p.1 p.2) :=
  continuous_eval.measurable

private theorem measurable_smoothed_height :
    Measurable (fun p : HeightCentre => smoothedHeight p.1.1 p.1.2 p.2) := by
  have he : Measurable (fun p : HeightCentre × Plane => p.1.1.2 p.2) :=
    measurable_height_eval.comp (measurable_fst.fst.snd.prodMk measurable_snd)
  have hi : Measurable (fun p : HeightCentre × Plane =>
      heatKernel p.1.1.1 (p.1.2 - p.2) * Real.exp (p.1.1.2 p.2)) := by
    unfold heatKernel
    fun_prop
  exact Real.measurable_log.comp
    (hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable

private noncomputable def tiltedDensity (p : HeightCentre) (y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel p.1.1 (p.2 - y) *
    Real.exp (p.1.2 y - smoothedHeight p.1.1 p.1.2 p.2))

private theorem measurable_tiltedDensity : Measurable (Function.uncurry tiltedDensity) := by
  have he : Measurable (fun p : HeightCentre × Plane => p.1.1.2 p.2) :=
    measurable_height_eval.comp (measurable_fst.fst.snd.prodMk measurable_snd)
  have hf := measurable_smoothed_height.comp (measurable_fst :
    Measurable (Prod.fst : HeightCentre × Plane → HeightCentre))
  unfold Function.uncurry tiltedDensity heatKernel
  fun_prop

private theorem measurable_tilted_measure :
    Measurable (fun p : HeightCentre => maximiser p.1.1 p.1.2 p.2) :=
  measurable_withDensity measurable_tiltedDensity

private theorem measurable_potential (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) :
    Measurable (torusPotential η d v l) := by
  have hi : Measurable (fun p : Plane × Plane => η p.2 * η (p.2 - p.1)) := by
    have hc : Continuous (η : Plane → ℝ) := η.contDiff.continuous
    exact (hc.measurable.comp measurable_snd).mul
      (hc.measurable.comp (measurable_snd.sub measurable_fst))
  have hm : Measurable η.autocorr := by
    unfold Mollifier.autocorr
    change Measurable (fun x : Plane => ((η : Plane → ℝ) ⋆ fun z => η (-z)) x)
    simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub] using
      (hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable
  have hs : Measurable (fun x : Plane => d⁻¹ • x) := by fun_prop
  have hr : Measurable (pairPotential η d v) :=
    measurable_const.mul (measurable_const.mul (hm.comp hs))
  let : Countable (lattice l) := (Set.countable_range _).to_subtype
  exact Measurable.tsum fun a : lattice l => hr.comp (measurable_id.sub_const (a : Plane))

private abbrev HeightCentres := (ℝ × Height) × (Plane × Plane)

private theorem measurable_tilted_pairing (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) :
    Measurable (fun p : HeightCentres =>
      pairing η d v l (maximiser p.1.1 p.1.2 p.2.1) (maximiser p.1.1 p.1.2 p.2.2)) := by
  let left (p : HeightCentres) : HeightCentre := (p.1, p.2.1)
  let right (p : HeightCentres) : HeightCentre := (p.1, p.2.2)
  have hl : Measurable left := measurable_fst.prodMk measurable_snd.fst
  have hr : Measurable right := measurable_fst.prodMk measurable_snd.snd
  have hd (p : HeightCentre) : Measurable (tiltedDensity p) :=
    measurable_tiltedDensity.comp measurable_prodMk_left
  have hfinite (p : HeightCentre) : ∀ᵐ y ∂(volume : Measure Plane), tiltedDensity p y < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hrewrite (p : HeightCentres) :
      pairing η d v l (maximiser p.1.1 p.1.2 p.2.1) (maximiser p.1.1 p.1.2 p.2.2) =
        ∫ y, (tiltedDensity (left p) y).toReal *
          ∫ z, (tiltedDensity (right p) z).toReal * torusPotential η d v l (y - z) := by
    unfold pairing
    change (∫ y, (∫ z, torusPotential η d v l (y - z)
      ∂volume.withDensity (tiltedDensity (right p))) ∂volume.withDensity (tiltedDensity (left p))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (hd _) (hfinite _)]
    simp_rw [integral_withDensity_eq_integral_toReal_smul (hd _) (hfinite _), smul_eq_mul]
  simp_rw [hrewrite]
  have hi : Measurable (fun p : (HeightCentres × Plane) × Plane =>
      (tiltedDensity (right p.1.1) p.2).toReal * torusPotential η d v l (p.1.2 - p.2)) :=
    (measurable_tiltedDensity.comp ((hr.comp measurable_fst.fst).prodMk measurable_snd)).ennreal_toReal.mul
      ((measurable_potential η d v l).comp (measurable_fst.snd.sub measurable_snd))
  have hj : Measurable (fun p : HeightCentres × Plane =>
      (tiltedDensity (left p.1) p.2).toReal *
        ∫ z, (tiltedDensity (right p.1) z).toReal * torusPotential η d v l (p.2 - z)) :=
    (measurable_tiltedDensity.comp ((hl.comp measurable_fst).prodMk measurable_snd)).ennreal_toReal.mul
      (hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable

private theorem markov_kernel_on_probability_locus (m : Height → Measure Plane)
    (hm : Measurable m) (x : Plane) :
    ∃ κ : Kernel Height Plane, IsMarkovKernel κ ∧
      ∀ h : Height, IsProbabilityMeasure (m h) → κ h = m h := by
  classical
  let good := {h : Height | m h Set.univ = 1}
  have hmass : Measurable (fun h => m h Set.univ) :=
    (Measure.measurable_coe (MeasurableSet.univ : MeasurableSet (Set.univ : Set Plane))).comp hm
  have hg : MeasurableSet good := measurableSet_eq_fun hmass measurable_const
  let k := good.piecewise m (fun _ => Measure.dirac x)
  let κ : Kernel Height Plane := ⟨k, hm.piecewise hg measurable_const⟩
  have hκ (h : Height) : κ h = k h := rfl
  have hgood (h : Height) (hh : h ∈ good) : κ h = m h :=
    (hκ h).trans (Set.piecewise_eq_of_mem _ _ _ hh)
  refine ⟨κ, ⟨fun h => ?_⟩, fun h hh => hgood h hh.measure_univ⟩
  by_cases hh : h ∈ good
  · rw [hgood h hh]
    exact ⟨hh⟩
  · rw [hκ, show k h = Measure.dirac x from Set.piecewise_eq_of_notMem _ _ _ hh]
    infer_instance

private theorem measurable_tilted_measure_fixed (s : ℝ) (x : Plane) :
    Measurable (fun h : Height => maximiser s h x) := by
  let i : Height → HeightCentre := fun h => ((s, h), x)
  have hi : Measurable i := by
    change Measurable (fun h : Height => ((s, h), x))
    exact (measurable_const (a := s)).prodMk measurable_id |>.prodMk (measurable_const (a := x))
  change Measurable ((fun p : HeightCentre => maximiser p.1.1 p.1.2 p.2) ∘ i)
  exact measurable_tilted_measure.comp hi

private theorem probability_of_periodic (s : ℝ) (hs : 0 < s) (l : ℝ≥0∞)
    (hl : 0 < l) (hlt : l < ⊤) (x : Plane) (h : Height) (hh : IsPeriodic l h) :
    IsProbabilityMeasure (maximiser s h x) := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hupper (y : Plane) : h y ≤ C := (le_abs_self (h y)).trans (hC y)
  exact HeightHeat.maximiser_probability (h := ⇑h) (C := C) hs h.continuous.measurable hupper x

private theorem periodic_markov_kernel (s : ℝ) (hs : 0 < s) (l : ℝ≥0∞)
    (hl : 0 < l) (hlt : l < ⊤) (x : Plane) :
    ∃ κ : Kernel Height Plane, IsMarkovKernel κ ∧
      ∀ h : Height, IsPeriodic l h → κ h = maximiser s h x := by
  obtain ⟨κ, hκ, hagree⟩ :=
    markov_kernel_on_probability_locus _ (measurable_tilted_measure_fixed s x) x
  exact ⟨κ, hκ, fun h hh => hagree h (probability_of_periodic s hs l hl hlt x h hh)⟩

/-- The height, endpoint measure and pair energy are jointly measurable in their parameters. -/
public theorem maximiserMeasurable : MaximiserMeasurable.Stmt := by
  unfold MaximiserMeasurable.Stmt
  exact ⟨measurable_smoothed_height, measurable_tilted_measure,
    fun η d v l _ _ => measurable_tilted_pairing η d v l, periodic_markov_kernel⟩

end KPZ.Foundations

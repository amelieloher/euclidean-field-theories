module

public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.CountingSlice
import SigmaModel.Proofs.Field.Dual.Conditional
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Restriction of the global scalar and one-form arrays

The squared norm of the read at finitely many labels is controlled by the
counting-measure gradient norm (L220, L230–L241).
-/

public section

open MeasureTheory SigmaModel.FormCalc

namespace SigmaModel.Bg.GradientFibre

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {n : ℕ} {μ : Measure (Config ι n)} [SFinite μ]
  (Q : Finset ι)

noncomputable def scalarArray (F : FunL2 μ) (q : Config ι n) : Arr ℂ Q n 0 :=
  arr (funArr (F q))

noncomputable def gradientArray (d : FormL2 μ) (q : Config ι n) : Arr ℂ Q n 1 :=
  arr (oneArr fun (x : Q) (i : Fin n) => d (q, (x : ι)) i)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [SFinite μ] in
theorem scalarArray_apply (F : FunL2 μ) (q : Config ι n) (I : Idx Q n 0) :
    scalarArray Q F q I = F q := by simp [scalarArray, arr, funArr]

omit [MeasurableSingletonClass ι] [Countable ι] [SFinite μ] in
theorem gradientArray_apply (d : FormL2 μ) (q : Config ι n) (I : Idx Q n 1) :
    gradientArray Q d q I = d (q, ((I 0).1 : ι)) (I 0).2 := by
  simp [gradientArray, arr, oneArr]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [SFinite μ] in
theorem measurable_scalarArray (F : FunL2 μ) : Measurable (scalarArray Q F) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact Measurable.of_eval fun I => by
    change Measurable fun q => scalarArray Q F q I
    simp_rw [scalarArray_apply]
    exact (Lp.stronglyMeasurable F).measurable

omit [MeasurableSingletonClass ι] [SFinite μ] in
theorem measurable_gradientArray (d : FormL2 μ) : Measurable (gradientArray Q d) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact Measurable.of_eval fun I => by
    change Measurable fun q => gradientArray Q d q I
    simp_rw [gradientArray_apply]
    exact (PiLp.continuous_apply 2 _ _).measurable.comp
      ((Lp.stronglyMeasurable d).measurable.comp (measurable_id.prodMk measurable_const))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [SFinite μ] in
theorem scalarArray_norm_sq (F : FunL2 μ) (q : Config ι n) :
    ‖scalarArray Q F q‖ ^ 2 = ‖F q‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [scalarArray_apply]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [SFinite μ] in
theorem scalarArray_memLp (F : FunL2 μ) : MemLp (scalarArray Q F) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_scalarArray Q F).aestronglyMeasurable).2
  simpa only [scalarArray_norm_sq] using
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

private theorem gradientCoord_memLp (d : FormL2 μ) (I : Idx Q n 1) :
    MemLp (fun q => gradientArray Q d q I) 2 μ := by
  have h : MemLp (fun q => d (q, ((I 0).1 : ι))) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable d).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2
      (countingSlice_sq_integral (Lp.memLp d) ((I 0).1 : ι)).1
  simpa only [gradientArray_apply] using h.eval_piLp (I 0).2

theorem gradientArray_memLp (d : FormL2 μ) : MemLp (gradientArray Q d) 2 μ :=
  MemLp.of_eval_piLp (gradientCoord_memLp Q d)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [SFinite μ] in
/-- Uniform scalar-array energy identity. -/
theorem scalarArray_energy (F : FunL2 μ) :
    (∫ q, ‖scalarArray Q F q‖ ^ 2 ∂μ) = ‖F‖ ^ 2 := by
  rw [PointDual.lp_norm_sq_eq_integral F Filter.EventuallyEq.rfl]
  simp_rw [scalarArray_norm_sq]

/-- A finite coordinate bound suffices for passing to conditional limits. -/
theorem gradientArray_energy (d : FormL2 μ) :
    (∫ q, ‖gradientArray Q d q‖ ^ 2 ∂μ) ≤
      (Fintype.card (Idx Q n 1) : ℝ) * ‖d‖ ^ 2 := by
  classical
  have hi (I : Idx Q n 1) : Integrable (fun q => ‖gradientArray Q d q I‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm
      (gradientCoord_memLp Q d I).aestronglyMeasurable).1 (gradientCoord_memLp Q d I)
  simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Idx Q n 1 => ℂ)]
  rw [integral_finsetSum _ (fun I _ => hi I), ← nsmul_eq_mul,
    ← Finset.card_univ (α := Idx Q n 1), ← Finset.sum_const]
  refine Finset.sum_le_sum fun I _ => ?_
  have hs := countingSlice_sq_integral (Lp.memLp d) ((I 0).1 : ι)
  rw [PointDual.lp_norm_sq_eq_integral d Filter.EventuallyEq.rfl]
  refine (integral_mono_ae (hi I) hs.1 (.of_forall fun q => ?_)).trans hs.2
  change ‖gradientArray Q d q I‖ ^ 2 ≤ ‖d (q, ((I 0).1 : ι))‖ ^ 2
  rw [gradientArray_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [SFinite μ] in
theorem scalarArray_sub (F G : FunL2 μ) :
    scalarArray Q (F - G) =ᵐ[μ] scalarArray Q F - scalarArray Q G := by
  filter_upwards [Lp.coeFn_sub F G] with q hq
  apply PiLp.ext
  intro I
  simp only [scalarArray_apply, PiLp.sub_apply, hq, Pi.sub_apply]

omit [MeasurableSingletonClass ι] [SFinite μ] in
theorem gradientArray_sub (d e : FormL2 μ) :
    gradientArray Q (d - e) =ᵐ[μ] gradientArray Q d - gradientArray Q e := by
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_sub d e)] with q hq
  have he := Measure.ae_count_iff.mp hq
  apply PiLp.ext
  intro I
  simp only [gradientArray_apply, PiLp.sub_apply, Pi.sub_apply, he]

end SigmaModel.Bg.GradientFibre


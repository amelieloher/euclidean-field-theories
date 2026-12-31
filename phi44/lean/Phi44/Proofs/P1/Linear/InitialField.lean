module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.P1.Linear.GreenFeature
import Phi44.Proofs.P1.Linear.HilbertRealization
import Phi44.Proofs.P1.Linear.Isonormal
import Phi44.Proofs.P1.Linear.Regularizer
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Realisation of the initial continuum Gaussian free field

The Gaussian features of the Green kernel are square-summably bounded on
the weighted Hilbert tests. This gives sample values in the tempered
distributions with the covariance at paper line 206.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace Phi44.Proofs.Linear

private noncomputable def C : ℝ := reconstructEval_norm_le.choose

private theorem C_nonneg : 0 ≤ C := reconstructEval_norm_le.choose_spec.1

private theorem eval_bound (u : RegularizedFrequency) (x : Space) :
    ‖reconstructEval x u‖ ≤ C * polyWeightInv x * ‖u‖ :=
  ((reconstructEval x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (reconstructEval_norm_le.choose_spec.2 x) (norm_nonneg u))

private theorem eval_integrable (u : RegularizedFrequency) :
    Integrable (fun x => reconstructEval x u) := by
  refine ((polyWeightInv_integrable.const_mul C).mul_const ‖u‖).mono'
    (reconstructEval_measurable u).aestronglyMeasurable (ae_of_all _ (eval_bound u))

private theorem feature_majorant_memLp {ν : ℝ} (hν : 0 < ν) :
    MemLp (fun p => C * greenFeature ν polyWeightInv p) 2 greenFeatureMeasure := by
  refine (greenFeature_memLp_of_product hν polyWeightInv_measurable ?_).const_smul C
  apply green_product_integrable_of_bounds ν polyWeightInv_measurable polyWeightInv_measurable
    polyWeightInv_integrable polyWeightInv_integrable zero_le_one
  intro x
  rw [Real.norm_of_nonneg (polyWeightInv_nonneg x)]
  exact polyWeightInv_le_one x

private theorem eval_green_bound {ν : ℝ} {p : ℝ × Space} (hp : 0 ≤ p.1) (u : RegularizedFrequency) :
    ‖greenFeature ν (fun x => reconstructEval x u) p‖ ≤
      C * greenFeature ν polyWeightInv p * ‖u‖ := by
  unfold greenFeature
  have hI := greenAtom_mul_integrable (ν := ν) hp polyWeightInv_integrable
  have hbound (x : Space) :
      ‖reconstructEval x u * greenAtom ν x p‖ ≤ (C * ‖u‖) * (polyWeightInv x * greenAtom ν x p) := by
    rw [norm_mul, Real.norm_of_nonneg (greenAtom_nonneg hp x)]
    exact (mul_le_mul_of_nonneg_right (eval_bound u x) (greenAtom_nonneg hp x)).trans_eq (by ring)
  refine (norm_integral_le_of_norm_le (hI.const_mul _) (ae_of_all _ hbound)).trans_eq ?_
  rw [integral_const_mul]
  ring

private noncomputable def realGreenLinear {ν : ℝ} (p : ℝ × Space) (hp : 0 ≤ p.1) :
    RegularizedFrequency →ₗ[ℝ] ℝ where
  toFun u := greenFeature ν (fun x => reconstructEval x u) p
  map_add' u v := by
    unfold greenFeature
    simp_rw [map_add, add_mul]
    exact integral_add (greenAtom_mul_integrable hp (eval_integrable u))
      (greenAtom_mul_integrable hp (eval_integrable v))
  map_smul' c u := by
    unfold greenFeature
    simp_rw [map_smul, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _

private noncomputable def greenKernel (ν : ℝ) (p : ℝ × Space) : RegularizedFrequency →L[ℝ] ℝ :=
  if hp : 0 ≤ p.1 then
    (realGreenLinear (ν := ν) p hp).mkContinuous (C * greenFeature ν polyWeightInv p) (eval_green_bound hp)
  else 0

private theorem greenKernel_apply {ν : ℝ} {p : ℝ × Space} (hp : 0 ≤ p.1) (u : RegularizedFrequency) :
    greenKernel ν p u = greenFeature ν (fun x => reconstructEval x u) p := by
  unfold greenKernel
  rw [dite_eq_left hp]
  rfl

private theorem greenKernel_measurable (ν : ℝ) (u : RegularizedFrequency) :
    Measurable (fun p => greenKernel ν p u) := by
  have he : (fun p => greenKernel ν p u) = {p : ℝ × Space | 0 ≤ p.1}.indicator
      (greenFeature ν (fun x => reconstructEval x u)) := by
    funext p
    by_cases hp : 0 ≤ p.1
    · have hmem : p ∈ {p : ℝ × Space | 0 ≤ p.1} := hp
      rw [greenKernel_apply hp u, indicator_of_mem hmem]
    · have hmem : p ∉ {p : ℝ × Space | 0 ≤ p.1} := hp
      unfold greenKernel
      rw [dite_eq_right hp, indicator_of_notMem hmem, zero_apply]
  rw [he]
  exact (greenFeature_measurable ν (reconstructEval_measurable u)).indicator
    (measurableSet_le measurable_const measurable_fst)

private theorem norm_greenKernel_le (ν : ℝ) :
    ∀ᵐ p ∂greenFeatureMeasure, ‖greenKernel ν p‖ ≤ ‖C * greenFeature ν polyWeightInv p‖ := by
  have hpos : ∀ᵐ p ∂greenFeatureMeasure, 0 < p.1 := by
    change ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Space), 0 < p.1
    exact (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × Space => 0 < p.1)
      (measurableSet_lt measurable_const measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr => ae_of_all _ fun _ => hr)
  filter_upwards [hpos] with p hp
  have hnonneg : 0 ≤ C * greenFeature ν polyWeightInv p :=
    mul_nonneg C_nonneg (integral_nonneg (fun x => mul_nonneg (polyWeightInv_nonneg x) (greenAtom_nonneg hp.le x)))
  rw [Real.norm_of_nonneg hnonneg]
  exact ContinuousLinearMap.opNorm_le_bound _ hnonneg fun u => by
    rw [greenKernel_apply hp.le]
    exact eval_green_bound hp.le u

private noncomputable def greenOperator {ν : ℝ} (hν : 0 < ν) :
    RegularizedFrequency →L[ℝ] Lp ℝ 2 greenFeatureMeasure :=
  kernelOperator (greenKernel ν) (fun u => (greenKernel_measurable ν u).aestronglyMeasurable)
    (feature_majorant_memLp hν) (norm_greenKernel_le ν)

private theorem greenOperator_ae {ν : ℝ} (hν : 0 < ν) (f : SchwartzTestFn) :
    greenOperator hν (regularizedTest f) =ᵐ[greenFeatureMeasure] greenFeature ν f := by
  have hpos : ∀ᵐ p ∂greenFeatureMeasure, 0 < p.1 := by
    change ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Space), 0 < p.1
    exact (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × Space => 0 < p.1)
      (measurableSet_lt measurable_const measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr => ae_of_all _ fun _ => hr)
  filter_upwards [kernelOperator_ae (greenKernel ν) (fun u =>
    (greenKernel_measurable ν u).aestronglyMeasurable) (feature_majorant_memLp hν) (norm_greenKernel_le ν)
    (regularizedTest f), hpos] with p hp hzero
  rw [show greenOperator hν (regularizedTest f) p = greenKernel ν p (regularizedTest f) from hp,
    greenKernel_apply hzero.le]
  simp only [reconstructEval_regularizedTest]

private theorem isGaussianProcess_of_test_laws {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → RealDistribution} {v : SchwartzTestFn → ℝ≥0}
    (hU : ∀ f, HasLaw (fun ω => U ω f) (gaussianReal 0 (v f)) P) :
    IsGaussianProcess (fun f ω => U ω f) P := by
  classical
  constructor
  intro I
  let X (ω : Ω) (i : I) := U ω i
  have hm : AEMeasurable X P := .of_eval fun i => (hU i).aemeasurable
  refine ⟨hm, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  let c (i : I) := L (Pi.single i 1)
  let f : SchwartzTestFn := ∑ i : I, c i • i.val
  refine ⟨0, v f, ?_⟩
  change (P.map X).map L = _
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm, ← (hU f).map_eq]
  apply Measure.map_congr
  apply ae_of_all
  intro ω
  change L (X ω) = U ω f
  dsimp only [f]
  rw [← L.sum_comp_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change L ((ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i) (X ω i)) = U ω (c i • i.val)
  rw [map_smul]
  have hx : X ω i = X ω i • (1 : ℝ) := by simp
  rw [hx, map_smul, map_smul]
  change X ω i * c i = c i * X ω i
  exact mul_comm _ _

private theorem realLp_pair_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (x y : Lp ℝ 2 P) : (∫ ω, x ω * y ω ∂P) = ⟪x, y⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  change x ω * y ω = ⟪x ω, y ω⟫_ℝ
  rw [Real.inner_apply, mul_comm]

/-- A measurable family of tempered evaluations of the centred continuum Gaussian free field. -/
public theorem exists_initialFreeField {ν : ℝ} (hν : 0 < ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → RealDistribution),
      IsProbabilityMeasure P ∧ Measurable (fun ω (f : SchwartzTestFn) => U ω f) ∧
        IsGaussianProcess (fun (f : SchwartzTestFn) ω => U ω f) P ∧
        (∀ f, ∫ ω, U ω f ∂P = 0) ∧
        ∀ f h, ∫ ω, U ω f * U ω h ∂P = freeFieldCovariance ν f h := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℝ 2 greenFeatureMeasure) := by
    unfold greenFeatureMeasure
    infer_instance
  obtain ⟨Ω, mΩ, P, A, hP, hA⟩ := exists_isonormal (Lp ℝ 2 greenFeatureMeasure)
  obtain ⟨ι, _, ⟨b⟩⟩ := realHilbertBasis_countable RegularizedFrequency
  have htrace := kernelOperator_summable b (greenKernel ν)
    (fun u => (greenKernel_measurable ν u).aestronglyMeasurable)
    (feature_majorant_memLp hν) (norm_greenKernel_le ν)
  have htrace' : Summable fun i => ‖greenOperator hν (b i)‖ ^ 2 := htrace
  let T := A.toContinuousLinearMap.comp (greenOperator hν)
  have hsum : Summable fun i => ‖T (b i)‖ ^ 2 := by
    simpa only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map] using htrace'
  obtain ⟨Z, _, hZ⟩ := hilbertRealization b T hsum
  borelize (↥RegularizedFrequency)
  let U (ω : Ω) : RealDistribution := (innerSL ℝ (Z ω)).comp regularizedTest
  have hm : Measurable (fun ω (f : SchwartzTestFn) => U ω f) := by
    apply Measurable.of_eval
    intro f
    change Measurable (fun ω => ⟪Z ω, regularizedTest f⟫_ℝ)
    exact continuous_inner.measurable.comp
      ((Lp.stronglyMeasurable Z).measurable.prodMk measurable_const)
  have hproj (f : SchwartzTestFn) :
      (fun ω => U ω f) =ᵐ[P] ⇑(A (greenOperator hν (regularizedTest f))) := by
    have hh := (innerSL ℝ (regularizedTest f)).coeFn_compLpL Z
    rw [hZ] at hh
    simpa only [U, T, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      LinearIsometry.coe_toContinuousLinearMap, real_inner_comm (regularizedTest f)] using hh.symm
  have hLaw (f : SchwartzTestFn) := (hA (greenOperator hν (regularizedTest f))).congr (hproj f)
  refine ⟨Ω, mΩ, P, U, hP, hm, isGaussianProcess_of_test_laws hLaw, ?_, ?_⟩
  · intro f
    exact (hLaw f).integral_eq.trans integral_id_gaussianReal
  · intro f h
    let x := greenOperator hν (regularizedTest f)
    let y := greenOperator hν (regularizedTest h)
    have hInt : (∫ ω, U ω f * U ω h ∂P) = ∫ ω, A x ω * A y ω ∂P :=
      integral_congr_ae ((hproj f).mul (hproj h))
    rw [hInt, realLp_pair_integral, A.inner_map_map, L2.inner_def, ← (greenFeature_covariance hν f h).2]
    apply integral_congr_ae
    filter_upwards [greenOperator_ae hν f, greenOperator_ae hν h] with p hf' hh'
    change ⟪x p, y p⟫_ℝ = greenFeature ν f p * greenFeature ν h p
    have hxf : x p = greenFeature ν f p := hf'
    have hyh : y p = greenFeature ν h p := hh'
    rw [hxf, hyh, Real.inner_apply, mul_comm]

end Phi44.Proofs.Linear

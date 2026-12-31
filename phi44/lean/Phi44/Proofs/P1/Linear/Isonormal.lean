module

public import Phi44.Defs.P1b.Noise
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Isonormal Gaussian processes and continuum white noise

Independent Gaussian coordinates give a linear isometry from a separable
real Hilbert space into Gaussian square-integrable random variables.
We use it on the space-time L² space for the noise at paper line 206.
-/

namespace Phi44.Proofs.Linear

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal InnerProductSpace

private noncomputable def standardGaussianProduct (ι : Type) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

private instance (ι : Type) : IsProbabilityMeasure (standardGaussianProduct ι) := by
  unfold standardGaussianProduct
  infer_instance

private theorem coordinateLaw {ι : Type} (i : ι) :
    HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal 0 1) (standardGaussianProduct ι) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

private theorem independentCoordinates (ι : Type) :
    iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (standardGaussianProduct ι) :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)

private noncomputable def gaussianCoordinate {ι : Type} (i : ι) :
    Lp ℝ 2 (standardGaussianProduct ι) :=
  ((coordinateLaw i).memLp (memLp_id_gaussianReal' 2 (by norm_num))).toLp _

private theorem gaussianCoordinate_ae {ι : Type} (i : ι) :
    ⇑(gaussianCoordinate i) =ᵐ[standardGaussianProduct ι] fun ω ↦ ω i :=
  MemLp.coeFn_toLp _

private theorem gaussianCoordinate_inner {ι : Type} [DecidableEq ι] (i j : ι) :
    ⟪gaussianCoordinate i, gaussianCoordinate j⟫_ℝ = if i = j then 1 else 0 := by
  rw [L2.inner_def]
  have hIntegral : (∫ ω, ⟪gaussianCoordinate i ω, gaussianCoordinate j ω⟫_ℝ
      ∂standardGaussianProduct ι) = ∫ ω, ω i * ω j ∂standardGaussianProduct ι := by
    apply integral_congr_ae
    filter_upwards [gaussianCoordinate_ae i, gaussianCoordinate_ae j] with ω hi hj
    rw [hi, hj, Real.inner_apply]
  rw [hIntegral]
  split_ifs with hij
  · subst j
    simp_rw [← pow_two]
    have h := (coordinateLaw i).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (by fun_prop)
    change (∫ ω, (ω i) ^ 2 ∂standardGaussianProduct ι) =
      ∫ x, x ^ 2 ∂gaussianReal 0 1 at h
    rw [h]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (show AEMeasurable (fun x : ℝ ↦ x) (gaussianReal 0 1) from
      measurable_id.aemeasurable)] at hv
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  · have h := (independentCoordinates ι).indepFun hij
    rw [h.integral_fun_mul_eq_mul_integral (coordinateLaw i).aemeasurable.aestronglyMeasurable
      (coordinateLaw j).aemeasurable.aestronglyMeasurable,
      (coordinateLaw i).integral_eq, integral_id_gaussianReal, zero_mul]

private theorem orthonormalGaussianCoordinates (ι : Type) :
    Orthonormal ℝ (gaussianCoordinate (ι := ι)) := by
  classical
  exact orthonormal_iff_ite.mpr gaussianCoordinate_inner

private theorem gaussianFiniteSumCharFun {ι : Type} (c : ι → ℝ) (s : Finset ι) (t : ℝ) :
    charFun ((standardGaussianProduct ι).map (fun ω ↦ ∑ i ∈ s, c i * ω i)) t =
      Complex.exp (∑ i ∈ s, -((c i : ℂ) ^ 2 * t ^ 2 / 2)) := by
  have hindep : iIndepFun (fun i (ω : ι → ℝ) ↦ c i * ω i) (standardGaussianProduct ι) :=
    (independentCoordinates ι).comp (fun i x ↦ c i * x) (by fun_prop)
  rw [(hindep.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ (gaussianReal_const_mul (coordinateLaw i) (c i)).aemeasurable)]
  rw [Complex.exp_sum]
  simp only [Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  have h := gaussianReal_const_mul (coordinateLaw i) (c i)
  rw [h.map_eq, charFun_gaussianReal]
  simp only [mul_zero, zero_mul, mul_one, NNReal.coe_mk, Complex.ofReal_pow,
    Complex.ofReal_zero, zero_sub]

/-- Distinct orthonormal vectors have distance greater than one, so the basis is discrete. -/
private theorem countableHilbertBasis {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E]
    {w : Set E} (b : HilbertBasis w ℝ E) (hb : ⇑b = ((↑) : w → E)) : Countable w := by
  classical
  have hd : IsDiscrete w := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    refine ⟨Metric.ball x 1, Metric.isOpen_ball, ?_⟩
    ext y
    constructor
    · rintro ⟨hyball, hy⟩
      by_contra hne
      have hxy : (⟨y, hy⟩ : w) ≠ ⟨x, hx⟩ := by
        intro h
        exact hne (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))
      have hortho := b.orthonormal
      rw [orthonormal_iff_ite, hb] at hortho
      have hsq := norm_sub_sq_real y x
      rw [show ⟪y, x⟫_ℝ = 0 by simpa [hxy] using hortho ⟨y, hy⟩ ⟨x, hx⟩,
        show ‖y‖ = 1 by simpa [hb] using b.orthonormal.1 ⟨y, hy⟩,
        show ‖x‖ = 1 by simpa [hb] using b.orthonormal.1 ⟨x, hx⟩] at hsq
      rw [Metric.mem_ball, dist_eq_norm] at hyball
      nlinarith [norm_nonneg (y - x)]
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨Metric.mem_ball_self zero_lt_one, hx⟩
  exact ((HereditarilyLindelofSpace.isLindelof w).countable_of_isDiscrete hd).to_subtype

private noncomputable def gaussianSeries (ι : Type) :
    lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (standardGaussianProduct ι) :=
  (orthonormalGaussianCoordinates ι).orthogonalFamily.linearIsometry

/-- The characteristic functions of the finite sums converge to the Gaussian with the
variance given by the square sum of the coefficients. -/
private theorem gaussianSeriesLaw {ι : Type} [Countable ι] (c : lp (fun _ : ι ↦ ℝ) 2) :
    HasLaw (gaussianSeries ι c) (gaussianReal 0 (‖c‖ ^ 2).toNNReal)
      (standardGaussianProduct ι) := by
  classical
  let P := standardGaussianProduct ι
  let S (s : Finset ι) : Lp ℝ 2 P := ∑ i ∈ s, c i • gaussianCoordinate i
  have hS : Tendsto S atTop (𝓝 (gaussianSeries ι c)) := by
    simpa [HasSum, SummationFilter.unconditional_filter, S, gaussianSeries,
      LinearIsometry.toSpanSingleton_apply] using
      ((orthonormalGaussianCoordinates ι).orthogonalFamily.hasSum_linearIsometry c)
  have hm (s : Finset ι) : AEMeasurable (S s) P := (Lp.aestronglyMeasurable (S s)).aemeasurable
  have hd := (tendstoInMeasure_of_tendsto_Lp hS).tendstoInDistribution hm
  have hmeas := (Lp.aestronglyMeasurable (gaussianSeries ι c)).aemeasurable
  let _ : IsProbabilityMeasure (P.map (gaussianSeries ι c)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).2 inferInstance
  refine ⟨hmeas, Measure.ext_of_charFun ?_⟩
  ext t
  have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    hd.tendsto (innerProbChar t)
  simp only [ProbabilityMeasure.coe_mk, ← charFun_eq_integral_innerProbChar] at hc
  have hvar : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, c i ^ 2) atTop (𝓝 (‖c‖ ^ 2)) := by
    simpa [HasSum, SummationFilter.unconditional_filter, Real.norm_eq_abs, sq_abs] using
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c)
  have hExp : Continuous (fun v : ℝ ↦ Complex.exp (-((v : ℂ) * t ^ 2 / 2))) := by fun_prop
  have ht := (hExp.continuousAt.tendsto.comp hvar)
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Real.coe_toNNReal _ (sq_nonneg _)]
  apply tendsto_nhds_unique hc
  refine ht.congr (fun s ↦ ?_)
  have hae : ⇑(S s) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * ω i := by
    refine (Lp.coeFn_finsetSum s _).trans ?_
    rw [← Finset.sum_fn s (fun i (ω : ι → ℝ) ↦ c i * ω i)]
    exact eventuallyEq_sum fun i _ ↦
      (Lp.coeFn_smul (c i) (gaussianCoordinate i)).trans
        ((gaussianCoordinate_ae i).fun_comp (fun x : ℝ ↦ c i * x))
  rw [Measure.map_congr hae, gaussianFiniteSumCharFun]
  simp only [Function.comp_apply, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.sum_div]

private theorem norm_sq_toLp {T : Type} [MeasurableSpace T] {ν : Measure T}
    {f : T → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, f t ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, Real.inner_apply, pow_two]

/-- Realise a separable real Hilbert space as Gaussian random variables. -/
public theorem exists_isonormal (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (A : E →ₗᵢ[ℝ] Lp ℝ 2 P), IsProbabilityMeasure P ∧
        ∀ x, HasLaw (A x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) P := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ E
  let _ : Countable w := countableHilbertBasis b hb
  let A := (gaussianSeries w).comp b.repr.toLinearIsometry
  refine ⟨w → ℝ, inferInstance, standardGaussianProduct w, A, inferInstance, ?_⟩
  intro x
  have h := gaussianSeriesLaw (b.repr x)
  rwa [LinearIsometryEquiv.norm_map] at h

/-- A separable real Hilbert space has a countably indexed Hilbert basis. -/
public theorem realHilbertBasis_countable (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι ℝ E) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ E
  exact ⟨w, countableHilbertBasis b hb, ⟨b⟩⟩

/-- Turn an isonormal map on (L²) into evaluations on measurable representatives. -/
public noncomputable def noiseFromIsonormal {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} {P : Measure Ω} (A : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 P)
    (f : T → ℝ) : Ω → ℝ :=
  open Classical in if hf : MemLp f 2 μ then ⇑(A (hf.toLp f)) else 0

public theorem noiseFromIsonormal_eval {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} {P : Measure Ω} (A : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 P)
    {f : T → ℝ} (hf : MemLp f 2 μ) :
    noiseFromIsonormal A f = ⇑(A (hf.toLp f)) := by
  unfold noiseFromIsonormal
  exact dite_eq_left hf

public theorem measurable_noiseFromIsonormal {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} {P : Measure Ω} (A : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 P) :
    Measurable (noiseLpCoordinates μ (noiseFromIsonormal A)) := by
  apply Measurable.of_eval
  intro f
  change Measurable (noiseFromIsonormal A f.1)
  rw [noiseFromIsonormal_eval A f.2]
  exact (Lp.stronglyMeasurable (A (f.2.toLp f.1))).measurable

public theorem isWhiteNoise_noiseFromIsonormal {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} {P : Measure Ω} (A : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hA : ∀ x, HasLaw (A x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) P) :
    IsWhiteNoise μ (noiseFromIsonormal A) P := by
  constructor
  · intro f hf
    rw [noiseFromIsonormal_eval A hf]
    simpa only [norm_sq_toLp hf] using hA (hf.toLp f)
  · intro a f g hf hg
    rw [noiseFromIsonormal_eval A hf, noiseFromIsonormal_eval A hg,
      noiseFromIsonormal_eval A ((hf.const_smul a).add hg),
      MemLp.toLp_add (hf.const_smul a) hg, MemLp.toLp_const_smul a hf, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (a • A (hf.toLp f)) (A (hg.toLp g)),
      Lp.coeFn_smul a (A (hf.toLp f))] with ω hadd hsmul
    exact hadd.trans (congrArg (· + A (hg.toLp g) ω) hsmul)

end Phi44.Proofs.Linear

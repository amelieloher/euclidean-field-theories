module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Flow
import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Integral
import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Moments

/-!
# Differentiability of the transition operator

The averaged derivative of a test of the height in (2.4) is a continuous linear
functional of the initial perturbation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.Foundations.SemigroupDerivative

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

local notation "E" => PeriodicHeight l

/-- The transition operator on scalar tests of the periodic height. -/
@[expose] public def mean (η : Mollifier) (d v : ℝ) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (f : E → ℝ) (g : E) : ℝ :=
  ∫ ω, f (state η d v ξ t g ω) ∂P

/-- The sample derivative of the evolved test. -/
public abbrev sampleDerivative (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (f : E → ℝ) (t : ℝ) (g : E) (ω : Ω) : E →L[ℝ] ℝ :=
  (fderiv ℝ f (state η d v ξ t g ω)).comp (tangent η d v ξ t g ω)

variable (b : Parameters η d v ξ P) (h1 : SmoothStart.Stmt) (h2 : FlowTangent.Stmt)

include b h1 in
public theorem Parameters.moment_bound (g : E) (N : ℕ) (T : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t ∈ Icc 0 T,
      (∫⁻ ω, ‖state η d v ξ t g ω‖ₑ ^ N ∂P) ≤ B := by
  obtain ⟨C, hC⟩ := (h1 η d v l b.cutoff_pos b.strength_nonneg b.cutoff_le b.period_lt_top
    Ω P ξ b.noise _ g.isPeriodic N).2.1 T
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun t ht => ?_⟩
  apply (lintegral_congr_ae ?_).le.trans (hC t ht)
  filter_upwards [b.ae_periodic ht.1 g.isPeriodic] with ω hw
  change ‖(state η d v ξ t g ω).1‖ₑ ^ N = _
  rw [BoundedContinuousFunction.enorm_eq_iSup_enorm]
  congr 1
  apply iSup_congr
  intro x
  rw [PeriodicHeight.toPeriodic_apply b.period_pos b.period_lt_top
    (flow η d v ξ 0 t g.1.toContinuousMap ω).continuous hw]

include b h1 in
/-- Every sample polynomial in the supremum norm has finite expectation. -/
public theorem Parameters.integrable_state_polynomial {t : ℝ} (ht : 0 ≤ t) (g : E) (N : ℕ) :
    Integrable (fun ω => (1 + ‖state η d v ξ t g ω‖) ^ N) P := by
  obtain ⟨B, hB, hbound⟩ := b.moment_bound h1 g N t
  exact integrable_polynomial
    (b.measurable_state ht g).norm.aestronglyMeasurable (ae_of_all _ fun _ => norm_nonneg _)
    N ((by simpa only [enorm_norm] using hbound t ⟨ht, le_rfl⟩ : _ ≤ B).trans_lt hB)

include b h2 in
/-- Contraction bounds the supremum norm of the evolved height by its initial norm plus the norm
of the flow from zero. -/
public theorem Parameters.ae_norm_state_le {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ g : E, ‖state η d v ξ t g ω‖ ≤ ‖state η d v ξ t 0 ω‖ + ‖g‖ := by
  filter_upwards [b.ae_contract h2 ht] with ω hw g
  calc
    ‖state η d v ξ t g ω‖ ≤
        ‖state η d v ξ t g ω - state η d v ξ t 0 ω‖ + ‖state η d v ξ t 0 ω‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := by
      have hh := hw 0 g
      rw [sub_zero] at hh
      rw [add_comm ‖state η d v ξ t 0 ω‖ ‖g‖]
      exact add_le_add_left hh _

/-- The polynomial of the evolved norm is bounded by the product of two polynomials. -/
public theorem state_poly_le {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ y + z) (hx : 0 ≤ x) (N : ℕ) :
    (1 + x) ^ N ≤ (1 + y) ^ N * (1 + z) ^ N := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by linarith)
  nlinarith only [h, mul_nonneg hy hz]

include b h1 in
/-- A continuously differentiable test of polynomial derivative growth is integrable. -/
public theorem Parameters.integrable_test {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {t : ℝ} (ht : 0 ≤ t) (g : E) :
    Integrable (fun ω => f (state η d v ξ t g ω)) P :=
  ((b.integrable_state_polynomial h1 ht g (N + 1)).const_mul (‖f 0‖ + C)).mono'
    (hf.continuous.measurable.comp (b.measurable_state ht g)).aestronglyMeasurable
    (ae_of_all _ fun _ => test_growth (hf.differentiable one_ne_zero) hC N hg _)

include b h2 in
/-- The norms of the sample derivatives are bounded by the test derivative norms. -/
public theorem Parameters.ae_sample_norm {f : E → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ g : E,
      ‖sampleDerivative η d v ξ f t g ω‖ ≤ ‖fderiv ℝ f (state η d v ξ t g ω)‖ := by
  filter_upwards [b.ae_tangent h2 ht] with ω hw g
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hw g).2.1)

include b h2 in
public theorem Parameters.aestronglyMeasurable_sample {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {t : ℝ} (ht : 0 ≤ t) (g a : E) :
    AEStronglyMeasurable (fun ω => sampleDerivative η d v ξ f t g ω a) P := by
  let : SecondCountableTopology E :=
    (closedEmbedding_height b.period_pos b.period_lt_top).isEmbedding.secondCountableTopology
  have hd := (contDiff_one_iff_fderiv.mp hf).2
  exact (continuous_fst.clm_apply continuous_snd :
    Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2)).comp_aestronglyMeasurable
    ((hd.comp_aestronglyMeasurable (b.measurable_state ht g).aestronglyMeasurable).prodMk
      (b.aestronglyMeasurable_tangent h2 ht g a))

include b h1 h2 in
/-- Each directional derivative of a test has finite expectation. -/
public theorem Parameters.integrable_sample {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {N : ℕ} (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {t : ℝ} (ht : 0 ≤ t) (g a : E) :
    Integrable (fun ω => sampleDerivative η d v ξ f t g ω a) P := by
  apply (((b.integrable_state_polynomial h1 ht g N).const_mul C).mul_const ‖a‖).mono'
    (b.aestronglyMeasurable_sample h2 hf ht g a)
  filter_upwards [b.ae_sample_norm h2 (f := f) ht] with ω hw
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hw g).trans (hg _)) (norm_nonneg _))

include b h1 h2 in
/-- The initial-height derivative of the mean is the mean of the directional derivatives. -/
public theorem Parameters.fderiv_mean_apply {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {t : ℝ} (ht : 0 ≤ t) (g : E) :
    DifferentiableAt ℝ (mean η d v P ξ t f) g ∧
      ∀ a : E, fderiv ℝ (mean η d v P ξ t f) g a =
        ∫ ω, sampleDerivative η d v ξ f t g ω a ∂P := by
  let B := fun ω => (C * (2 + ‖g‖) ^ N) * (1 + ‖state η d v ξ t 0 ω‖) ^ N
  have hB := (b.integrable_state_polynomial h1 ht 0 N).const_mul (C * (2 + ‖g‖) ^ N)
  have hlocal : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball g 1,
      ‖sampleDerivative η d v ξ f t z ω‖ ≤ B ω := by
    filter_upwards [b.ae_sample_norm h2 (f := f) ht, b.ae_norm_state_le h2 ht] with ω hw hn z hz
    have hz' : ‖z - g‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hzg : ‖z‖ ≤ 1 + ‖g‖ := (norm_le_norm_sub_add z g).trans
      (add_le_add_left hz'.le _)
    refine (hw z).trans ((hg _).trans ?_)
    have hb := state_poly_le (norm_nonneg (state η d v ξ t 0 ω))
      (add_nonneg zero_le_one (norm_nonneg g))
      ((hn z).trans (add_le_add_right hzg _)) (norm_nonneg _) N
    dsimp [B]
    calc
      _ ≤ C * ((1 + ‖state η d v ξ t 0 ω‖) ^ N * (1 + (1 + ‖g‖)) ^ N) :=
        mul_le_mul_of_nonneg_left hb hC
      _ = _ := by rw [← add_assoc]; ring
  have hd : ∀ᵐ ω ∂P, ∀ z : E, HasFDerivAt
      (fun q => f (state η d v ξ t q ω)) (sampleDerivative η d v ξ f t z ω) z := by
    filter_upwards [b.ae_tangent h2 ht] with ω hw z
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp z (hw z).1
  have hf' := hasFDerivAt_integrateDirections g (b.integrable_test h1 hf hC hg ht)
    (b.integrable_sample h1 h2 hf hg ht g) B hB hd hlocal
  exact ⟨hf'.differentiableAt, fun a => by
    rw [show fderiv ℝ (mean η d v P ξ t f) g = _ from hf'.fderiv, integrateDirections_apply]⟩

end KPZ.Foundations.SemigroupDerivative

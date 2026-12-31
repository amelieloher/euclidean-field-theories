module

public import SigmaModel.Proofs.Point.DifferenceGraph.SmoothIntegral
public import SigmaModel.Proofs.Bg.Sphere.Zonal.Kernel
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Smooth rotation-equivariant averages on finite products (L7429–L7431). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The simultaneous product kernel in ambient coordinates. -/
def ambientKernel (o : Sph n) (ε : ℝ) (uv : (ι → Amb n) × (ι → Amb n)) : ℝ :=
  ∏ i, Zonal.oneSiteJet ε (∫ q, zonalProfile ε o q ∂sphUnif n) []
    (uv.1 i, uv.2 i)

theorem ambientKernel_smooth (o : Sph n) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientKernel (ι := ι) o ε) := by
  unfold ambientKernel
  apply contDiff_prod
  intro i _
  exact (Zonal.smooth_oneSiteJet ε _ []).comp (by fun_prop)

/-- The normalized product zonal density. -/
def kernel (ε : ℝ) (q v : Config ι n) : ℝ :=
  ∏ i, zonalDensity ε (q i) (v i)

theorem kernel_eq (o : Sph n) {ε : ℝ} (hε : 0 < ε) (q v : Config ι n) :
    ambientKernel o ε (ambientConfig q, ambientConfig v) = kernel ε q v := by
  unfold ambientKernel kernel
  apply Finset.prod_congr rfl
  intro i _
  exact Zonal.oneSiteJet_nil hε o (q i) (v i)

omit [Fintype ι] in
theorem continuous_ambientConfig : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem kernel_continuous (o : Sph n) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun z : Config ι n × Config ι n => kernel ε z.1 z.2) := by
  simp_rw [← kernel_eq o hε]
  exact (ambientKernel_smooth o ε).continuous.comp
    ((continuous_ambientConfig.comp continuous_fst).prodMk
      (continuous_ambientConfig.comp continuous_snd))

theorem kernel_nonneg (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (q v : Config ι n) : 0 ≤ kernel ε q v :=
  Finset.prod_nonneg fun i _ =>
    ((ZonalDensity.proof n hn ε hε hε' (q i)).2.2.2 (v i)).1

theorem kernel_symm (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (q v : Config ι n) : kernel ε q v = kernel ε v q := by
  apply Finset.prod_congr rfl
  intro i _
  exact ((ZonalDensity.proof n hn ε hε hε' (q i)).2.2.2 (v i)).2.1

theorem kernel_mass (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (q : Config ι n) : (∫ v, kernel ε q v ∂productUnif ι n) = 1 := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  unfold kernel productUnif
  rw [integral_fintype_prod_eq_prod]
  simp only [(ZonalDensity.proof n hn ε hε hε' _).2.2.1, Finset.prod_const_one]

theorem kernel_support (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (q v : Config ι n) (h : kernel ε q v ≠ 0) (i : ι) :
    dist (q i) (v i) ≤ 2 * ε := by
  apply le_of_not_gt
  intro hi
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (((ZonalDensity.proof n hn ε hε hε' (q i)).2.2.2 (v i)).2.2.1 hi)

theorem kernel_rotation (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (q v : Config ι n) :
    kernel ε (siteRot g q) (siteRot g v) = kernel ε q v := by
  apply Finset.prod_congr rfl
  intro i _
  exact ((ZonalDensity.proof n hn ε hε hε' (q i)).2.2.2 (v i)).2.2.2 (g i)

/-- The ambient extension of the product average. -/
def smoothAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : Sph n) (ε : ℝ) (F : Config ι n → E) (u : ι → Amb n) : E :=
  ∫ v, ambientKernel o ε (u, ambientConfig v) • F v ∂productUnif ι n

theorem smoothAverage_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (o : Sph n) (ε : ℝ) {F : Config ι n → E}
    (hF : Integrable F (productUnif ι n)) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothAverage o ε F) :=
  smooth_integral_kernel (ambientKernel_smooth o ε) continuous_ambientConfig hF

theorem smoothAverage_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : Sph n) {ε : ℝ} (hε : 0 < ε) (F : Config ι n → E) (q : Config ι n) :
    smoothAverage o ε F (ambientConfig q) =
      ∫ v, kernel ε q v • F v ∂productUnif ι n := by
  simp only [smoothAverage, kernel_eq o hε]

section L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]

local notation "area" => productUnif ι n

/-- The zonal averaging operator on square-integrable classes. -/
def averageClass [IsFiniteMeasure area] (o : Sph n) (ε : ℝ) (F : Lp E 2 area) :
    Lp E 2 area :=
  ContinuousMap.toLp 2 area ℝ
    ⟨_, (smoothAverage_smooth o ε ((Lp.memLp F).integrable (by norm_num))).continuous.comp
      continuous_ambientConfig⟩

theorem averageClass_ae [IsFiniteMeasure area] (o : Sph n) (ε : ℝ) (F : Lp E 2 area) :
    averageClass o ε F =ᵐ[area] fun q => smoothAverage o ε F (ambientConfig q) :=
  ContinuousMap.coeFn_toLp _ _

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem norm_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : Lp E 2 μ) : ‖F‖ ^ 2 = ∫ q, ‖F q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem kernel_jensen [IsFiniteMeasure area] (o : Sph n) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (q : Config ι n) (F : Lp E 2 area) :
    ‖smoothAverage o ε F (ambientConfig q)‖ ^ 2 ≤
      ∫ v, kernel ε q v * ‖F v‖ ^ 2 ∂area := by
  have hk0' := kernel_continuous (ι := ι) o hε
  have hpair : Continuous (fun v : Config ι n => (q, v)) :=
    continuous_const.prodMk continuous_id
  have hk' := hk0'.comp hpair
  have hk : Continuous (kernel ε q) := by simpa only [Function.comp_def] using hk'
  let k := kernel ε q
  let ν := Measure.withDensity area (fun v => ENNReal.ofReal (k v))
  have hkm : Measurable (fun v => ENNReal.ofReal (k v)) := hk.measurable.ennreal_ofReal
  have hk0 : ∀ v, 0 ≤ k v := kernel_nonneg hn hε hε' q
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hki : Integrable k area := hk.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change (Measure.withDensity area _) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hki (.of_forall hk0)]
    simp [k, kernel_mass hn hε hε' q]
  have he (f : Config ι n → ℝ) :
      (∫ v, f v ∂ν) = ∫ v, k v • f v ∂area := by
    rw [integral_withDensity_eq_integral_toReal_smul hkm (by simp)]
    simp only [ENNReal.toReal_ofReal (hk0 _)]
  have hF : Integrable (fun v => ‖F v‖) area :=
    ((Lp.memLp F).integrable (by norm_num)).norm
  have hF2 : Integrable (fun v => ‖F v‖ ^ 2) area :=
    (Lp.memLp F).integrable_norm_pow (by norm_num)
  have hi : Integrable (fun v => ‖F v‖) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hkm (by simp)).mpr
    simpa only [ENNReal.toReal_ofReal (hk0 _), smul_eq_mul] using
      hF.bdd_mul hk.aestronglyMeasurable (.of_forall fun v => hB v (Set.mem_univ _))
  have hi2 : Integrable (fun v => ‖F v‖ ^ 2) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hkm (by simp)).mpr
    simpa only [ENNReal.toReal_ofReal (hk0 _), smul_eq_mul] using
      hF2.bdd_mul hk.aestronglyMeasurable (.of_forall fun v => hB v (Set.mem_univ _))
  have hJ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuousOn_id.pow 2) isClosed_Ici (.of_forall fun v => norm_nonneg (F v)) hi hi2
  rw [smoothAverage_eq o hε]
  calc
    _ ≤ (∫ v, ‖F v‖ ∂ν) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [he (fun v => ‖F v‖)]
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 _), smul_eq_mul] using
        (norm_integral_le_integral_norm (μ := area) (f := fun v => k v • F v))
    _ ≤ _ := by
      rw [he (fun v => ‖F v‖ ^ 2)] at hJ
      exact hJ

theorem averageClass_norm_le [IsFiniteMeasure area] (o : Sph n) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (F : Lp E 2 area) :
    ‖averageClass o ε F‖ ≤ ‖F‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _)
  rw [norm_sq_integral, norm_sq_integral]
  have hF2 : Integrable (fun v => ‖F v‖ ^ 2) area :=
    (Lp.memLp F).integrable_norm_pow (by norm_num)
  have hk := kernel_continuous (ι := ι) o hε
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hprod : Integrable (fun z : Config ι n × Config ι n =>
      kernel ε z.1 z.2 * ‖F z.2‖ ^ 2) (Measure.prod area area) :=
    (hF2.comp_snd area).bdd_mul hk.aestronglyMeasurable
      (.of_forall fun z => hB z (Set.mem_univ _))
  calc
    _ ≤ ∫ q, ∫ v, kernel ε q v * ‖F v‖ ^ 2 ∂area ∂area := by
      apply integral_mono_ae ((Lp.memLp (averageClass o ε F)).integrable_norm_pow
        (by norm_num : (2 : ℕ) ≠ 0)) hprod.integral_prod_left
      filter_upwards [averageClass_ae o ε F] with q hq
      rw [hq]
      exact kernel_jensen o hn hε hε' q F
    _ = _ := by
      rw [integral_integral_swap hprod]
      apply integral_congr_ae
      refine .of_forall fun v => ?_
      have h : (fun q => kernel ε q v * ‖F v‖ ^ 2) =
          fun q => kernel ε v q * ‖F v‖ ^ 2 :=
        funext fun q => congrArg (· * ‖F v‖ ^ 2) (kernel_symm hn hε hε' q v)
      change (∫ q, kernel ε q v * ‖F v‖ ^ 2 ∂area) = ‖F v‖ ^ 2
      rw [h, integral_mul_const, kernel_mass hn hε hε' v, one_mul]

/-- Evaluating a zonal average at a fixed point is a bounded linear functional
of the input class, also for vector-valued functions. -/
def kernelEvaluation [IsFiniteMeasure area] (o : Sph n) {ε : ℝ} (hε : 0 < ε)
    (q : Config ι n) : Lp E 2 area →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ (E := E) ℝ).lpPairing area 2 2
    (ContinuousMap.toLp 2 area ℝ ⟨kernel ε q, by
      have hc := (kernel_continuous (ι := ι) o hε).comp
        (continuous_const.prodMk continuous_id : Continuous fun v : Config ι n => (q, v))
      simpa only [Function.comp_def] using hc⟩)

omit [SecondCountableTopology E] in
theorem kernelEvaluation_eq [IsFiniteMeasure area] (o : Sph n) {ε : ℝ} (hε : 0 < ε)
    (q : Config ι n) (F : Lp E 2 area) :
    kernelEvaluation o hε q F = smoothAverage o ε F (ambientConfig q) := by
  rw [smoothAverage_eq o hε]
  unfold kernelEvaluation
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) area
    (⟨kernel ε q, _⟩ : C(Config ι n, ℝ))] with v hv
  change ((ContinuousMap.toLp 2 area ℝ ⟨kernel ε q, _⟩ : Lp ℝ 2 area) v) • F v =
    kernel ε q v • F v
  rw [hv]
  rfl

theorem averageClass_sub [IsFiniteMeasure area] (o : Sph n) {ε : ℝ} (hε : 0 < ε)
    (F G : Lp E 2 area) :
    averageClass o ε (F - G) = averageClass o ε F - averageClass o ε G := by
  apply Lp.ext
  filter_upwards [averageClass_ae o ε (F - G), averageClass_ae o ε F,
    averageClass_ae o ε G, Lp.coeFn_sub (averageClass o ε F) (averageClass o ε G)]
      with q h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃, ← kernelEvaluation_eq o hε,
    ← kernelEvaluation_eq o hε, ← kernelEvaluation_eq o hε, map_sub]

private theorem uniform_average_error (o : Sph n) (hn : 0 < n)
    [IsProbabilityMeasure area] (F : C(Config ι n, E)) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ 1 / 2 → 2 * ε < δ → ∀ q,
      ‖smoothAverage o ε (ContinuousMap.toLp 2 area ℝ F : Lp E 2 area)
        (ambientConfig q) - F q‖ ≤ a := by
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) a ha
  refine ⟨δ, hδ, fun ε hε hε' hεδ q => ?_⟩
  have hk0 : ∀ v, 0 ≤ kernel ε q v := kernel_nonneg hn hε hε' q
  have hkc := kernel_continuous (ι := ι) o hε
  have hc : Continuous (kernel ε q) := by
    have ht := hkc.comp (continuous_const.prodMk continuous_id :
      Continuous fun v : Config ι n => (q, v))
    simpa only [Function.comp_def] using ht
  have hi : Integrable (kernel ε q) area :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : (∫ v, kernel ε q v • F q ∂area) = F q := by
    rw [integral_smul_const, kernel_mass hn hε hε' q, one_smul]
  rw [smoothAverage_eq o hε]
  have he : (∫ v, kernel ε q v •
      (ContinuousMap.toLp 2 area ℝ F : Lp E 2 area) v ∂area) =
      ∫ v, kernel ε q v • F v ∂area := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) area F] with v hv
    rw [hv]
  have hiF : Integrable (fun v => kernel ε q v • F v) area :=
    (hc.smul F.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he, ← hs, ← integral_sub hiF (hi.smul_const (F q))]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∫ v, ‖kernel ε q v • (F v - F q)‖ ∂area := norm_integral_le_integral_norm _
    _ ≤ ∫ v, kernel ε q v * a ∂area := by
      apply integral_mono
      · exact ((hc.smul (F.continuous.sub continuous_const)).norm
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact hi.mul_const _
      · intro v
        change ‖kernel ε q v • (F v - F q)‖ ≤ kernel ε q v * a
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 v)]
        by_cases hv : kernel ε q v = 0
        · simp [hv]
        · apply mul_le_mul_of_nonneg_left _ (hk0 v)
          rw [← dist_eq_norm]
          apply (hF ?_).le
          rw [dist_comm]
          exact ((dist_pi_le_iff (by positivity)).2 (kernel_support hn hε hε' q v hv)).trans_lt hεδ
    _ = a := by rw [integral_mul_const, kernel_mass hn hε hε' q, one_mul]

/-- Product averages converge strongly to the identity in product area. -/
theorem averageClass_tendsto (o : Sph n) (hn : 0 < n) [IsProbabilityMeasure area]
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hε' : ∀ k, ε k ≤ 1 / 2)
    (hε0 : Tendsto ε atTop (𝓝 0)) (F : Lp E 2 area) :
    Tendsto (fun k => averageClass o (ε k) F) atTop (𝓝 F) := by
  apply Metric.tendsto_nhds.mpr
  intro a ha
  obtain ⟨_, ⟨G, rfl⟩, hG⟩ := Metric.mem_closure_iff.mp
    ((ContinuousMap.toLp_denseRange E area ℝ (p := 2) (by simp)) F) (a / 4) (by positivity)
  let g : Lp E 2 area := ContinuousMap.toLp 2 area ℝ G
  change dist F g < a / 4 at hG
  obtain ⟨δ, hδ, hGD⟩ := uniform_average_error o hn G (show 0 < a / 4 by positivity)
  have hsmall : ∀ᶠ k in atTop, 2 * ε k < δ :=
    ((tendsto_const_nhds.mul hε0).congr' (Eventually.of_forall fun _ => rfl)).eventually
      (gt_mem_nhds (show 2 * (0 : ℝ) < δ by simpa))
  filter_upwards [hsmall] with k hk
  have hdist : dist (averageClass o (ε k) g) g ≤ a / 4 := by
    rw [dist_eq_norm]
    have hnorm := Lp.norm_le_of_ae_bound (f := averageClass o (ε k) g - g)
      (show 0 ≤ a / 4 by positivity) (by
        filter_upwards [Lp.coeFn_sub (averageClass o (ε k) g) g,
          averageClass_ae o (ε k) g, ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) area G]
          with q h₁ h₂ h₃
        rw [h₁, Pi.sub_apply, h₂]
        change ‖smoothAverage o (ε k) g (ambientConfig q) - g q‖ ≤ a / 4
        rw [show g q = G q from h₃]
        exact hGD _ (hε k) (hε' k) hk q)
    simpa [measureUnivNNReal] using hnorm
  have hcontract : dist (averageClass o (ε k) F) (averageClass o (ε k) g) ≤ dist F g := by
    rw [dist_eq_norm, dist_eq_norm, ← averageClass_sub o (hε k)]
    exact averageClass_norm_le o hn (hε k) (hε' k) (F - g)
  calc
    _ ≤ dist (averageClass o (ε k) F) (averageClass o (ε k) g) +
        dist (averageClass o (ε k) g) F := dist_triangle _ _ _
    _ ≤ dist F g + (dist (averageClass o (ε k) g) g + dist g F) :=
      add_le_add hcontract (dist_triangle _ _ _)
    _ < a := by rw [dist_comm g F]; linarith

end L2

end

end SigmaModel.DifferenceGraph



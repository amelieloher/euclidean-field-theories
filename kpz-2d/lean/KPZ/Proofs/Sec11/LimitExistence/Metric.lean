module

public import KPZ.Proofs.Foundations.LimitExtraction.WeightedCompactOpenMetric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Compact-open distances for the spatial slices in Step 2 of the proof of Theorem 11.1.
Closed balls for the product norm are products of closed spatial balls. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.LimitExistenceProof

variable (E : Type) [NormedAddCommGroup E] [ProperSpace E]

@[expose] public def spatialExhaustion : CompactExhaustion E where
  toFun j := Metric.closedBall 0 (j + 1 : ℝ)
  isCompact' j := isCompact_closedBall _ _
  subset_interior_succ' j := by
    have h : (j : ℝ) + 1 < ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    refine (Metric.closedBall_subset_ball h).trans ?_
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  iUnion_eq' := eq_univ_of_forall fun x => by
    obtain ⟨j, hj⟩ := exists_nat_ge (dist x 0)
    exact mem_iUnion.2 ⟨j, Metric.mem_closedBall.2 (by linarith)⟩

@[expose, instance_reducible] public noncomputable def spatialMetric : MetricSpace C(E, ℝ) :=
  let hm := Foundations.weightedCompactOpenMetric E (spatialExhaustion E)
  @MetricSpace.replaceUniformity C(E, ℝ) inferInstance hm.choose
    (congrArg (@UniformSpace.uniformity C(E, ℝ)) hm.choose_spec.1.symm)

private theorem spatial_dist_formula (f g : C(E, ℝ)) :
    @dist _ (spatialMetric E).toDist f g =
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * min 1 (⨆ x : spatialExhaustion E j, |f x - g x|) :=
  (Foundations.weightedCompactOpenMetric E (spatialExhaustion E)).choose_spec.2 f g

variable {E}

public noncomputable def spatialDistance (j : ℕ) (f g : C(E, ℝ)) : ℝ :=
  letI : CompactSpace (spatialExhaustion E j) :=
    isCompact_iff_compactSpace.1 ((spatialExhaustion E).isCompact j)
  let r : C(spatialExhaustion E j, E) := ⟨Subtype.val, continuous_subtype_val⟩
  dist (f.comp r) (g.comp r)

public theorem continuous_spatialDistance (j : ℕ) :
    Continuous (fun z : C(E, ℝ) × C(E, ℝ) => spatialDistance j z.1 z.2) := by
  let : CompactSpace (spatialExhaustion E j) :=
    isCompact_iff_compactSpace.1 ((spatialExhaustion E).isCompact j)
  unfold spatialDistance
  exact ((ContinuousMap.continuous_precomp _).comp continuous_fst).dist
    ((ContinuousMap.continuous_precomp _).comp continuous_snd)

public theorem spatialDistance_le (j : ℕ) (f g : C(E, ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : E, ‖x‖ ≤ (j : ℝ) + 1 → |f x - g x| ≤ r) : spatialDistance j f g ≤ r := by
  let : CompactSpace (spatialExhaustion E j) :=
    isCompact_iff_compactSpace.1 ((spatialExhaustion E).isCompact j)
  unfold spatialDistance
  rw [ContinuousMap.dist_le hr]
  intro x
  have hx : (x : E) ∈ Metric.closedBall 0 (j + 1 : ℝ) := x.property
  exact h x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)

public theorem spatialDistance_nonneg (j : ℕ) (f g : C(E, ℝ)) :
    0 ≤ spatialDistance j f g := by
  let : CompactSpace (spatialExhaustion E j) :=
    isCompact_iff_compactSpace.1 ((spatialExhaustion E).isCompact j)
  unfold spatialDistance
  exact dist_nonneg

@[expose] public noncomputable def weight (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

private theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  positivity

private theorem summable_weight : Summable weight :=
  (summable_nat_add_iff 1).2 summable_geometric_two

private theorem spatial_dist_eq (f g : C(E, ℝ)) :
    @dist _ (spatialMetric E).toDist f g = ∑' j, weight j * min 1 (spatialDistance j f g) := by
  rw [spatial_dist_formula]
  congr 1
  funext j
  unfold spatialDistance
  simp only [ContinuousMap.dist_eq_iSup, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Real.dist_eq, weight]

private theorem summable_terms (f g : C(E, ℝ)) :
    Summable (fun j => weight j * min 1 (spatialDistance j f g)) :=
  .of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg j)
    (le_min zero_le_one (spatialDistance_nonneg j f g)))
    (fun j => mul_le_of_le_one_right (weight_nonneg j) (min_le_left _ _)) summable_weight

public theorem spatial_dist_le_truncation (f g : C(E, ℝ)) (N : ℕ) :
    @dist _ (spatialMetric E).toDist f g ≤
      (∑ j ∈ Finset.range N, weight j * spatialDistance j f g) + ∑' j, weight (j + N) := by
  rw [spatial_dist_eq, ← (summable_terms f g).sum_add_tsum_nat_add N]
  refine add_le_add (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (weight_nonneg j)) ?_
  exact ((summable_nat_add_iff N).2 (summable_terms f g)).tsum_le_tsum
    (fun j => mul_le_of_le_one_right (weight_nonneg _) (min_le_left _ _))
    ((summable_nat_add_iff N).2 summable_weight)

public theorem measurable_spatialDistance [SecondCountableTopology E]
    {A : Type} [MeasurableSpace A] {a b : A → C(E, ℝ)} (ha : Measurable a) (hb : Measurable b)
    (j : ℕ) : Measurable (fun ω => spatialDistance j (a ω) (b ω)) := by
  let r : C(spatialExhaustion E j, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let : CompactSpace (spatialExhaustion E j) :=
    isCompact_iff_compactSpace.1 ((spatialExhaustion E).isCompact j)
  have hc : Continuous (fun f : C(E, ℝ) => f.comp r) := ContinuousMap.continuous_precomp r
  exact (hc.measurable.comp ha).dist (hc.measurable.comp hb)

public theorem spatial_dist_small_mean [SecondCountableTopology E] {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {a b : A → C(E, ℝ)} (ha : Measurable a) (hb : Measurable b)
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ}
    (h : ∀ j < N, (∫⁻ ω, ENNReal.ofReal (spatialDistance j (a ω) (b ω)) ∂μ) ≤
      ENNReal.ofReal (B * ((j : ℝ) + 2) ^ 2)) :
    (∫⁻ ω, ENNReal.ofReal (@dist _ (spatialMetric E).toDist (a ω) (b ω)) ∂μ) ≤
      ENNReal.ofReal (B * (∑ j ∈ Finset.range N, weight j * ((j : ℝ) + 2) ^ 2) +
        ∑' j, weight (j + N)) := by
  have hm (j : ℕ) : Measurable (fun ω => ENNReal.ofReal (spatialDistance j (a ω) (b ω))) :=
    ENNReal.measurable_ofReal.comp (measurable_spatialDistance ha hb j)
  have ht : 0 ≤ ∑' j, weight (j + N) := tsum_nonneg fun j => weight_nonneg _
  have hs : ∀ j (ω : A), 0 ≤ weight j * spatialDistance j (a ω) (b ω) :=
    fun j ω => mul_nonneg (weight_nonneg j) (spatialDistance_nonneg j _ _)
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
    (spatial_dist_le_truncation (a ω) (b ω) N)).trans ?_
  have hsum (ω : A) : ENNReal.ofReal ((∑ j ∈ Finset.range N,
      weight j * spatialDistance j (a ω) (b ω)) + ∑' j, weight (j + N)) =
      (∑ j ∈ Finset.range N, ENNReal.ofReal (weight j) *
        ENNReal.ofReal (spatialDistance j (a ω) (b ω))) + ENNReal.ofReal (∑' j, weight (j + N)) := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => hs j ω) ht,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => hs j ω)]
    simp_rw [ENNReal.ofReal_mul (weight_nonneg _)]
  simp_rw [hsum]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add (mul_nonneg hB (Finset.sum_nonneg fun j _ =>
      mul_nonneg (weight_nonneg j) (sq_nonneg _))) ht,
    lintegral_finsetSum _ (f := fun j ω => ENNReal.ofReal (weight j) *
      ENNReal.ofReal (spatialDistance j (a ω) (b ω)))
      (fun j _ => measurable_const.mul (hm j)), Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hB
      (mul_nonneg (weight_nonneg j) (sq_nonneg _)))]
  refine add_le_add_left (Finset.sum_le_sum ?_) _
  intro j hj
  rw [lintegral_const_mul _ (hm j)]
  rw [mul_left_comm, ENNReal.ofReal_mul (weight_nonneg j)]
  exact mul_le_mul_right (h j (Finset.mem_range.1 hj)) _

public theorem weight_tail_tendsto :
    Tendsto (fun N => ∑' j, weight (j + N)) atTop (𝓝 0) := by
  have he (N : ℕ) : (∑' j, weight (j + N)) = weight N * 2 := by
    simp only [weight, show ∀ j : ℕ, j + N + 1 = N + 1 + j from fun j => by omega,
      pow_add, tsum_mul_left, tsum_geometric_two]
  simp_rw [he, weight, pow_succ]
  simpa only [zero_mul] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (1 / 2)).mul_const 2

@[expose] public noncomputable def radiusSum : ℝ :=
  ∑' j, weight j * ((j : ℝ) + 2)^2

private theorem summable_radiusSum : Summable (fun j => weight j * ((j : ℝ) + 2)^2) := by
  have h := (summable_nat_add_iff 2).2
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num))
  convert h.mul_left (2 : ℝ) using 1
  funext j
  simp only [weight, Nat.cast_add, show j + 2 = (j + 1) + 1 from rfl, pow_succ]
  ring

public theorem radiusSum_nonneg : 0 ≤ radiusSum :=
  tsum_nonneg fun j => mul_nonneg (weight_nonneg j) (sq_nonneg _)

public theorem weight_radius_sum_le (N : ℕ) :
    ∑ j ∈ Finset.range N, weight j * ((j : ℝ) + 2)^2 ≤ radiusSum :=
  summable_radiusSum.sum_le_tsum _ (fun j _ => mul_nonneg (weight_nonneg j) (sq_nonneg _))

public theorem spatialDistance_self (j : ℕ) (f : C(E, ℝ)) : spatialDistance j f f = 0 := by
  let : CompactSpace (spatialExhaustion E j) :=
    isCompact_iff_compactSpace.1 ((spatialExhaustion E).isCompact j)
  unfold spatialDistance
  exact dist_self _

public theorem spatialDistance_comm (j : ℕ) (f g : C(E, ℝ)) :
    spatialDistance j f g = spatialDistance j g f := by
  let : CompactSpace (spatialExhaustion E j) :=
    isCompact_iff_compactSpace.1 ((spatialExhaustion E).isCompact j)
  unfold spatialDistance
  exact dist_comm _ _

private theorem eLpNorm'_le_of_moment {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hf : ∀ ω, 0 ≤ f ω) {p B : ℝ} (hp : 0 < p)
    (h : (∫⁻ ω, (ENNReal.ofReal (f ω)) ^ p ∂μ) ≤ ENNReal.ofReal B ^ p) :
    eLpNorm' f p μ ≤ ENNReal.ofReal B := by
  apply (ENNReal.rpow_le_rpow_iff hp).1
  rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp]
  simpa only [Real.enorm_eq_ofReal (hf _)] using h

public theorem spatial_dist_moment [SecondCountableTopology E] {A : Type} [MeasurableSpace A]
    (μ : Measure A) {a b : A → C(E, ℝ)} (ha : Measurable a) (hb : Measurable b)
    {p B : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (h : ∀ j, (∫⁻ ω, ENNReal.ofReal (spatialDistance j (a ω) (b ω)) ^ p ∂μ) ≤
      ENNReal.ofReal (B * ((j : ℝ) + 2)^2) ^ p) :
    (∫⁻ ω, (@edist _ (spatialMetric E).toEDist (a ω) (b ω)) ^ p ∂μ) ≤
      ENNReal.ofReal (B * radiusSum) ^ p := by
  let : MetricSpace C(E, ℝ) := spatialMetric E
  let d (j : ℕ) (ω : A) := spatialDistance j (a ω) (b ω)
  let f (j : ℕ) (ω : A) := weight j * min 1 (d j ω)
  let F (N : ℕ) (ω : A) := ∑ j ∈ Finset.range N, f j ω
  have hf₀ j ω : 0 ≤ f j ω := mul_nonneg (weight_nonneg j)
    (le_min zero_le_one (spatialDistance_nonneg j _ _))
  have hF₀ N ω : 0 ≤ F N ω := Finset.sum_nonneg fun j _ => hf₀ j ω
  have hf j : Measurable (f j) :=
    measurable_const.mul (measurable_const.min (measurable_spatialDistance ha hb j))
  have hF N : Measurable (F N) := Finset.measurable_sum _ fun j _ => hf j
  have hFp N : eLpNorm' (F N) p μ ≤ ENNReal.ofReal (B * radiusSum) := by
    have hfj j : eLpNorm' (f j) p μ ≤ ENNReal.ofReal (B * (weight j * ((j : ℝ) + 2)^2)) := by
      have hh := eLpNorm'_le_of_moment (fun ω => spatialDistance_nonneg j (a ω) (b ω))
        (zero_lt_one.trans_le hp) (h j)
      have hd : eLpNorm' (fun ω => min 1 (d j ω)) p μ ≤ eLpNorm' (d j) p μ := by
        apply (ENNReal.rpow_le_rpow_iff (zero_lt_one.trans_le hp)).1
        rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' (zero_lt_one.trans_le hp),
          ← lintegral_rpow_enorm_eq_rpow_eLpNorm' (zero_lt_one.trans_le hp)]
        refine lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ (zero_le_one.trans hp)
        rw [Real.enorm_eq_ofReal (le_min zero_le_one (spatialDistance_nonneg j _ _)),
          Real.enorm_eq_ofReal (spatialDistance_nonneg j (a ω) (b ω))]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      change eLpNorm' (weight j • fun ω => min 1 (d j ω)) p μ ≤ _
      rw [eLpNorm'_const_smul _ (zero_lt_one.trans_le hp),
        Real.enorm_eq_ofReal (weight_nonneg j), mul_left_comm B, ENNReal.ofReal_mul (weight_nonneg j)]
      exact mul_le_mul_right (hd.trans hh) _
    calc
      _ ≤ ∑ j ∈ Finset.range N, eLpNorm' (f j) p μ := by
        have he : F N = ∑ j ∈ Finset.range N, f j := by ext ω; simp [F, Finset.sum_apply]
        rw [he]
        exact eLpNorm'_sum_le (fun j _ => (hf j).aestronglyMeasurable) hp
      _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (B * (weight j * ((j : ℝ) + 2)^2)) :=
        Finset.sum_le_sum fun j _ => hfj j
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hB
          (mul_nonneg (weight_nonneg j) (sq_nonneg _))), ← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (weight_radius_sum_le N) hB)
  let U (N : ℕ) (ω : A) := ENNReal.ofReal (F N ω) ^ p
  have hU N : Measurable (U N) :=
    ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp (hF N))
  have hmono : Monotone U := by
    intro N M hNM ω
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (zero_le_one.trans hp)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun j _ _ => hf₀ j ω
  have hc (ω : A) : (edist (a ω) (b ω)) ^ p ≤ ⨆ N, U N ω := by
    have hlim : Tendsto (fun N => F N ω) atTop (𝓝 (dist (a ω) (b ω))) := by
      rw [spatial_dist_eq]
      exact (summable_terms (a ω) (b ω)).hasSum.tendsto_sum_nat
    rw [edist_dist]
    exact le_of_tendsto
      ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).ennrpow_const p)
      (Eventually.of_forall fun N => le_iSup (fun k => U k ω) N)
  refine (lintegral_mono hc).trans ?_
  rw [lintegral_iSup hU hmono]
  refine iSup_le fun N => ?_
  have he := ENNReal.rpow_le_rpow (hFp N) (zero_le_one.trans hp)
  rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' (zero_lt_one.trans_le hp)] at he
  simpa only [U, Real.enorm_eq_ofReal (hF₀ N _)] using he

end KPZ.LimitExistenceProof

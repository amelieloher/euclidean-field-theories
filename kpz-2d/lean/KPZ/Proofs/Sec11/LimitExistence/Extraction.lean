module

public import KPZ.Statements.Sec11.LimitSteps
public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec11.LimitExistence.Temporal
import KPZ.Proofs.Sec11.LimitExistence.Tightness
import KPZ.Proofs.Foundations.LimitExtraction.FiniteListLimits
import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
import KPZ.Proofs.Sec11.LimitIndependence.HeightMeasurability
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Extract the joint finite-list laws of Step 2 of the proof of Theorem 11.1 using
a countable dense subset in each time domain. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.LimitExistenceProof

variable {η : Mollifier} {Cw δ cs G : ℝ} {S : ℕ → StationaryScale η Cw}

public abbrev SliceSample := (OrderedTimes ⊕ ℝ) → KernelSlice × Height

private theorem approximated_in_mean {E I : Type} [NormedAddCommGroup E] [ProperSpace E]
    [SecondCountableTopology E] [MetricSpace I]
    {F : ∀ n, I → (S n).Ω → C(E, ℝ)} (hm : ∀ n i, Measurable (F n i))
    {i : I} {q : ℕ → I} (hq : Tendsto q atTop (𝓝 i))
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (h : ∀ᶠ a in atTop, ∀ j : ℕ, ∀ᶠ n in atTop,
      (∫⁻ ω, ENNReal.ofReal (spatialDistance j (F n i ω) (F n (q a) ω)) ∂(S n).P) ≤
        ENNReal.ofReal (C * dist i (q a) ^ β * ((j : ℝ)+2)^2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ᶠ n in atTop,
      (∫ ω, min 1 (@dist _ (spatialMetric E).toDist (F n i ω) (F n (q a) ω)) ∂(S n).P) ≤ ε := by
  let : MetricSpace C(E, ℝ) := spatialMetric E
  intro ε hε
  obtain ⟨N, hN⟩ := (weight_tail_tendsto.eventually (gt_mem_nhds (half_pos hε))).exists
  have hd : Tendsto (fun a => dist i (q a)) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := i)).dist hq
  have hlim : Tendsto (fun a => C * dist i (q a) ^ β * radiusSum) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hd.rpow_const_nhds_zero hβ).const_mul C).mul_const radiusSum
  filter_upwards [h, hlim.eventually (gt_mem_nhds (half_pos hε))] with a ha ha'
  have hn := (Finset.range N).eventually_all.2 (fun j _ => ha j)
  filter_upwards [hn] with n hn
  have hB : 0 ≤ C * dist i (q a) ^ β := by positivity
  have hdist := spatial_dist_small_mean (S n).P (hm n i) (hm n (q a)) hB
    (fun j hj => hn j (Finset.mem_range.2 hj))
  have hupper : C * dist i (q a) ^ β *
        (∑ j ∈ Finset.range N, weight j * ((j : ℝ)+2)^2) + (∑' j, weight (j + N)) ≤ ε := by
    have hh := mul_le_mul_of_nonneg_left (weight_radius_sum_le N) hB
    linarith
  have hc : Measurable (fun ω => min 1 (dist (F n i ω) (F n (q a) ω))) :=
    measurable_const.min ((hm n i).dist (hm n (q a)))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ =>
    le_min zero_le_one dist_nonneg) hc.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  exact (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
    (hdist.trans (ENNReal.ofReal_le_ofReal hupper))

private theorem tight_pad {E F : Type} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] [T2Space F] {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → E} (hX : ∀ n, Measurable (X n))
    (h : IsTightMeasureSet (range fun n => (P n).map (X n))) {f : E → F} (hf : Continuous f) :
    IsTightMeasureSet (range fun n => (P n).map (f ∘ X n)) := by
  apply (h.map hf).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨(P n).map (X n), mem_range_self n, Measure.map_map hf.measurable (hX n)⟩

private noncomputable def prelimitFamily (S : ℕ → StationaryScale η Cw) (n : ℕ) (ω : (S n).Ω) :
    SliceSample
  | .inl st => ((S n).continuousSlice η st ω, 0)
  | .inr t => (0, (S n).heightSlice t ω)

private theorem measurable_prelimitFamily (n : ℕ) (i : OrderedTimes ⊕ ℝ) :
    Measurable (fun ω => prelimitFamily S n ω i) := by
  cases i with
  | inl st =>
    exact (fixedTimes_measurable_continuousSlice (S n).toKernelScale st).prodMk measurable_const
  | inr t =>
    exact measurable_const.prodMk (fixedTimes_measurable_heightSlice (S n) t)

public theorem extract_slices (h1 : scaled_kernel_estimates.Stmt)
    (h2 : Foundations.scaled_height_estimates.Stmt) (hCw : 1 ≤ Cw)
    (hG : HasUniformGrowthBounds η Cw δ cs G)
    (hS : IsJointScaling η (fun n => (S n).toKernelScale)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (ν : Measure SliceSample) (_ : IsProbabilityMeasure ν),
        ∀ (k m : ℕ) (times : Fin k → OrderedTimes) (heightTimes : Fin m → ℝ),
          TendstoInDistribution
            (fun n (ω : (S (φ n)).Ω) =>
              ((fun i => (S (φ n)).continuousSlice η (times i) ω),
                fun j => (S (φ n)).heightSlice (heightTimes j) ω)) atTop
            (fun ω => ((fun i => (ω (.inl (times i))).1), fun j => (ω (.inr (heightTimes j))).2))
            (fun n => (S (φ n)).P) ν := by
  let : MetricSpace KernelSlice := spatialMetric (Plane × Plane)
  let : MetricSpace Height := spatialMetric Plane
  let : Nonempty OrderedTimes := ⟨⟨(0, 1), zero_lt_one⟩⟩
  let D : Set (OrderedTimes ⊕ ℝ) :=
    Sum.inl '' range (denseSeq OrderedTimes) ∪ Sum.inr '' range (denseSeq ℝ)
  have hD : D.Countable := ((countable_range _).image _).union ((countable_range _).image _)
  have hT (i : OrderedTimes ⊕ ℝ) : IsTightMeasureSet
      (range fun n => (S n).P.map (fun ω => prelimitFamily S n ω i)) := by
    cases i with
    | inl st =>
      exact tight_pad (X := fun n => (S n).continuousSlice η st)
        (f := fun z : KernelSlice => (z, (0 : Height)))
        (fun n => fixedTimes_measurable_continuousSlice (η := η) (S n).toKernelScale st)
        (kernel_tight h1 hCw hG hS st) (continuous_id.prodMk continuous_const)
    | inr t =>
      exact tight_pad (X := fun n => (S n).heightSlice t)
        (f := fun z : Height => ((0 : KernelSlice), z))
        (fun n => fixedTimes_measurable_heightSlice (S n) t)
        (height_tight h2 hCw hG hS t) (continuous_const.prodMk continuous_id)
  have ha (i : OrderedTimes ⊕ ℝ) : ∃ q : ℕ → D, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ᶠ n in atTop,
        (∫ ω, min 1 (dist (prelimitFamily S n ω i) (prelimitFamily S n ω (q a))) ∂(S n).P) ≤ ε := by
    cases i with
    | inl st =>
      obtain ⟨q, hqD, hq⟩ := mem_closure_iff_seq_limit.1
        (show st ∈ closure (range (denseSeq OrderedTimes)) from
          (denseRange_denseSeq OrderedTimes).closure_eq ▸ mem_univ st)
      refine ⟨fun a => ⟨.inl (q a), Or.inl ⟨q a, hqD a, rfl⟩⟩, ?_⟩
      obtain ⟨e, ρ, he, he1, hρ, hw⟩ := kernel_time_window st
      obtain ⟨C, hC, hC'⟩ := kernel_temporal h1 hCw hG hS (p := 1) le_rfl he he1
      have hh := approximated_in_mean
        (F := fun n st => (S n).continuousSlice η st)
        (fun n st => fixedTimes_measurable_continuousSlice (η := η) (S n).toKernelScale st)
        hq hC.le (div_pos hG.1 (by norm_num) : 0 < δ/4) ?_
      · simpa only [prelimitFamily, dist_prod_same_right] using hh
      · filter_upwards [hq.eventually (Metric.ball_mem_nhds st hρ)] with a ha j
        obtain ⟨h₁, h₂, h₃⟩ := hw st (q a) (by rwa [dist_self]) ha
        simpa only [ENNReal.rpow_one] using hC' st (q a) h₁ h₂ h₃ j
    | inr s =>
      obtain ⟨q, hqD, hq⟩ := mem_closure_iff_seq_limit.1
        (show s ∈ closure (range (denseSeq ℝ)) from
          (denseRange_denseSeq ℝ).closure_eq ▸ mem_univ s)
      refine ⟨fun a => ⟨.inr (q a), Or.inr ⟨q a, hqD a, rfl⟩⟩, ?_⟩
      obtain ⟨C, hC, hC'⟩ := height_temporal h2 hCw hG hS (p := 1) le_rfl
      have hh := approximated_in_mean
        (F := fun n s => (S n).heightSlice s)
        (fun n s => fixedTimes_measurable_heightSlice (S n) s)
        hq hC.le (div_pos hG.1 (by norm_num) : 0 < δ/2) ?_
      · simpa only [prelimitFamily, dist_prod_same_left] using hh
      · filter_upwards [hq.eventually (Metric.ball_mem_nhds s zero_lt_one)] with a ha j
        have hdist : dist s (q a) ≤ 1 := (dist_comm _ _).trans_le ha.le
        simpa only [ENNReal.rpow_one] using hC' s (q a) hdist j
  obtain ⟨φ, hφ, ν, hν, h⟩ := Foundations.finiteListLimits (OrderedTimes ⊕ ℝ)
    (KernelSlice × Height) (fun n => (S n).Ω) (fun n => (S n).P)
    (prelimitFamily S) measurable_prelimitFamily hT D hD ha
  refine ⟨φ, hφ, ν, hν, ?_⟩
  intro k m t s
  let : SecondCountableTopology KernelSlice := ContinuousMap.instSecondCountableTopology
  let : SecondCountableTopology Height := ContinuousMap.instSecondCountableTopology
  let : BorelSpace (Fin k → KernelSlice) := Pi.borelSpace
  let : BorelSpace (Fin m → Height) := Pi.borelSpace
  let i : Fin (k + m) → OrderedTimes ⊕ ℝ :=
    Fin.addCases (fun j => .inl (t j)) (fun j => .inr (s j))
  let f (z : Fin (k+m) → KernelSlice × Height) :=
    ((fun j : Fin k => (z (Fin.castAdd m j)).1), fun j : Fin m => (z (Fin.natAdd k j)).2)
  have hc : Continuous f :=
    (continuous_pi fun j => continuous_fst.comp (continuous_apply (Fin.castAdd m j))).prodMk
      (continuous_pi fun j => continuous_snd.comp (continuous_apply (Fin.natAdd k j)))
  simpa only [Function.comp_def, f, i, Fin.addCases_left, Fin.addCases_right, prelimitFamily]
    using (h (k+m) i).continuous_comp hc

end KPZ.LimitExistenceProof
